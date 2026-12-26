import Kpz.Fluctuation.RectangularScale
import Kpz.Fluctuation.Linear

/-!
# The strong limit of rectangular charge cuts

The register entries are affine functions of individual spin
generators. Their constant part is the normalized trace and their
linear coefficient has a nonzero limit after rescaling. This
recovers the cut of any traceless charge by linearity.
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

open Kpz.Profile.Cut

lemma strong_constant_cut {U : ∀ N, Gate (A N) d} (hb : Located b) :
    Strong (fun N => (U N).bn 1 (b N)) := by
  have h := (reach_one (L:=fun _ => 0) (d:=d)).strong
    ((hb.add (located_const 1)).sub sized_zero.located) sized_zero
  refine h.congr (Eventually.of_forall fun N => ?_)
  have h₁ := cut_distance (U N) 1 (b N) (n:=0) 1
  rw [map_one,map_one,sub_self,ms_zero] at h₁
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith :
    ‖(U N).bn 1 (b N) - emb (b N+1-↑(0:ℕ)) 0 1‖ = 0))).symm

theorem strong_generator (h : Scaling s u r v) (hb : Located b) (i j : Fin d) :
    Strong (fun N => (N:ℂ)⁻¹ •
      ((D N).realGate S hS ha.le ha₁ (u N)).bn (generators (D N) i j) (b N)) := by
  let U := fun N => (D N).realGate S hS ha.le ha₁ (u N)
  have he := rectangular_entries D hS ha₁ ha h hb j i
  obtain ⟨c,hc⟩ := h.settles (d:=d) a j i
  have hm := (strong_constant_cut (U:=U) hb).smul_limit hc
  have hw := h.weak a
  refine ((he.sub hm).smul_limit (hw.limit.inv₀ hw.nonzero)).congr ?_
  filter_upwards [hw.limit.eventually_ne hw.nonzero] with N hN
  change ((N:ℂ)*coefficient a (s N) (u N))⁻¹ •
    ((U N).bn (entries (U N) j i) (b N) - equilibrium a (s N) (u N) j i • (U N).bn 1 (b N)) = _
  have hz := right_ne_zero_of_mul hN
  unfold U
  rw [entries,rectangular_entry _ hS ha₁ ha,bn_add,bn_smul,bn_smul,add_sub_cancel_left,
    smul_smul,mul_inv,mul_assoc,inv_mul_cancel₀ hz,mul_one]

omit [NeZero d] in
lemma spin_expansion (q : Mat (Fin d)) (ht : ntr q = 0) :
    q = ∑ i, ∑ j, q i j • spin i j := by
  have h := congrArg ntr (matrix_eq_sum_eu q)
  simp only [ntr_sum,ntr_smul,ht] at h
  simp only [spin,smul_sub,sum_sub_distrib,smul_smul,← Finset.sum_smul]
  rw [← matrix_eq_sum_eu,← h,zero_smul,sub_zero]

lemma cut_sum {ι : Type} (U : Gate α d) (Q : ι → Mat α) (x : ℤ) (s : Finset ι) :
    U.bn (∑ i ∈ s, Q i) x = ∑ i ∈ s, U.bn (Q i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [sum_empty,zero_smul] using bn_smul U (1 : Mat α) 0 x
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,bn_add,ih]

theorem rectangular_cut (h : Scaling s u r v) (hb : Located b) {q : Mat (Fin d)}
    (ht : trace q = 0) :
    Strong (fun N => (N:ℂ)⁻¹ •
      ((D N).realGate S hS ha.le ha₁ (u N)).bn ((D N).action q) (b N)) := by
  have h₁ := strong_sum univ fun i _ => strong_sum univ fun j _ =>
    (strong_generator D hS ha₁ ha h hb i j).smul (q i j)
  refine h₁.congr (Eventually.of_forall fun N => ?_)
  conv_rhs => rw [spin_expansion q (ntr_eq_zero_of_trace _ ht)]
  simp only [map_sum,map_smul,cut_sum,bn_smul,Finset.smul_sum,smul_comm (N:ℂ)⁻¹,
    generators,spin]

end Kpz.Fluctuation
