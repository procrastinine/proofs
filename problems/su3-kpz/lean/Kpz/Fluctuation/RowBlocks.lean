import Kpz.Fluctuation.ChargeCut

/-!
# A row acting on the spin of an interval

Summing the conservation identity over a block leaves the original
spin and two endpoint cuts. Strong convergence of the cuts therefore
gives strong convergence of the block after one row.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Profile.Optical Kpz.Profile.Scatter.RectangleModule

variable {A : ℕ → Type} [∀ N, Fintype (A N)] [∀ N, DecidableEq (A N)] [∀ N, Nonempty (A N)]
  {a m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  {s : ℕ → ℕ} {u : ℕ → ℝ} {r v : ℝ} {b : ℕ → ℤ}
  (D : ∀ N, RectangleModule (A N) d a (s N))
  (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)

variable {q : Mat (Fin d)}

lemma row_block {U : Gate α d} {Q : Mat α} {lam : ℂ}
    (h : U.ChargeGate Q q lam) (b : ℤ) (n : ℕ) :
    U.Trow (qL q b n) = qL q b n + U.bn Q (b-1) - U.bn Q (b+n-1) := by
  induction n with
  | zero => simp [qL]
  | succ n ih =>
    have e : qL q b (n+1) = qL q b n + qv q (b+n) := by rw [qL,sum_range_succ]; rfl
    rw [e,map_add,ih,U.Trow_qv h]
    push_cast
    rw [show b+((n:ℤ)+1)-1=b+n by omega]
    abel

lemma block_embedding (b : ℤ) (h : k ≤ n) (q : Mat (Fin d)) :
    emb b n (spinSum h q) = qL q b k := by
  rw [spinSum,emb_sum,qL,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => emb_loc _ _ _

def field (q : Mat (Fin d)) (b : ℕ → ℤ) (L : ℕ → ℕ) (N : ℕ) :=
  (N:ℂ)⁻¹ • qL q (b N) (L N)

lemma strong_field (hb : Located b) (hL : Sized L) (ht : trace q = 0) :
    Strong (field q b L) := by
  have h := (reach_linear (L:=L) (R:=L) (fun _ => le_rfl) hL
    (ntr_eq_zero_of_trace _ ht)).strong hb hL
  exact h.congr (Eventually.of_forall fun N => by rw [field,emb_smul,block_embedding])

theorem rectangular_block (h : Scaling s u r v) (hb : Located b)
    (hL : Sized L) (ht : trace q = 0) :
    Strong (fun N => ((D N).realGate S hS ha.le ha₁ (u N)).Trow (field q b L N)) := by
  have h₁ := rectangular_cut D hS ha₁ ha h (hb.sub (located_const 1)) ht
  have h₂ := rectangular_cut D hS ha₁ ha h ((hb.add hL.located).sub (located_const 1)) ht
  refine (((strong_field hb hL ht).add h₁).sub h₂).congr (Eventually.of_forall fun N => ?_)
  rw [field,map_smul,row_block (complex_charge (D N) hS ha₁ ha ht (u N)),smul_sub,smul_add]

end Kpz.Fluctuation
