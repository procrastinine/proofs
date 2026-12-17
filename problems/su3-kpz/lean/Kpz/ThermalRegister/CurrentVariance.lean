import Kpz.ThermalRegister.CurrentSource
import Kpz.ThermalCurrent.VertexQuadraticAssembly
import Kpz.ThermalCurrent.VertexQuadraticDimensions

/-!
# The variance of a reducible register

The level of index j contributes its quadratic Casimir weighted
by its physical dimension. Pairing j with s-j shows that increasing
dimensions can only strengthen the lower bound. No dimension
asymptotics or classification of the summands are needed.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀}
    {Q ρ : Mat α} {L : Law} {z : ℂ}


open Kpz.ThermalCurrent.ShortRoot

lemma level_pair {j k : ℕ} (hh : 3 ≤ h₀) {a b : ℝ} (ha : 0 ≤ a)
    (hb : a ≤ b) (h : j ≤ k) :
    ((j:ℝ) + k)^2 * (a+b) ≤ 2 * (levelCas j h₀ * a + levelCas k h₀ * b) := by
  have hv (i : ℕ) : 2 * (i:ℝ)^2 ≤ levelCas i h₀ := by
    rw [levelCas]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i)
      (show 0 ≤ h₀-1 by linarith)]
  have hk : (j:ℝ)^2 ≤ (k:ℝ)^2 := by gcongr
  have h₁ := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hb)
  have h₂ := mul_nonneg (sq_nonneg ((j:ℝ)-k)) (add_nonneg ha (ha.trans hb))
  linarith [mul_le_mul_of_nonneg_right (hv j) ha,mul_le_mul_of_nonneg_right (hv k) (ha.trans hb)]

lemma level_mean {r : ℕ → ℕ} (hh : 3 ≤ h₀) (hr : Monotone r) (s : ℕ) :
    (s:ℝ)^2 * (∑ j ∈ range (s+1), (r j:ℝ)) ≤
      2 * ∑ j ∈ range (s+1), levelCas j h₀ * (r j:ℝ) := by
  have he (j : ℕ) (hj : j ∈ range (s+1)) :
      (s:ℝ)^2 * (r j + (r (s-j):ℝ)) ≤ 2 * (levelCas j h₀ * (r j:ℝ) +
        levelCas (s-j) h₀ * (r (s-j):ℝ)) := by
    have hs : (j:ℝ) + (s-j:ℕ) = s := by
      exact_mod_cast Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))
    rcases le_total j (s-j) with h|h
    · rw [← hs]
      exact level_pair hh (Nat.cast_nonneg _) (Nat.cast_le.mpr (hr h)) h
    · rw [← hs,add_comm (j:ℝ),add_comm (r j:ℝ),add_comm (levelCas j h₀ * _)]
      exact level_pair hh (Nat.cast_nonneg _) (Nat.cast_le.mpr (hr h)) h
  have hsum := sum_le_sum he
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,sum_add_distrib] at hsum
  have rev (f : ℕ → ℝ) : (∑ j ∈ range (s+1), f (s-j)) = ∑ j ∈ range (s+1), f j := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect f (s+1)
  rw [rev (fun j => (r j:ℝ)),rev (fun j => levelCas j h₀ * (r j:ℝ))] at hsum
  linarith

omit [NeZero d] in
lemma trace_variance (P : Quadratic V α s h₀) :
    ntr P.K = ((((N:ℝ) * variance P):ℝ):ℂ) := by
  simp only [K,cas,ntr_sum,trace_orth,ite_true,Finset.sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast]

lemma trace_levels {ι : ℕ → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (Q : Slices α ι s) (f : ℕ → ℝ) :
    Matrix.trace (Q.diag (fun j => (f j:ℂ) • 1)) =
      ((∑ j ∈ range (s+1), f j * (Fintype.card (ι j):ℝ):ℝ):ℂ) := by
  rw [Slices.diag,Matrix.trace_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,Q.iso j (Nat.le_of_lt_succ (mem_range.mp hj)),
    Matrix.one_mul,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_natCast]

omit [NeZero d] in
lemma tower_trace (T : Ladder V h₀) (Q : Slices α T.base s) :
    Matrix.trace (T.create Q).K =
      ((∑ j ∈ range (s+1), levelCas j h₀ * ((T.level j).n:ℝ):ℝ):ℂ) := by
  change Matrix.trace (cas (Q.total T.A)) = _
  rw [Q.casimir,trace_levels]
  simp only [Ladder.A,Ladder.base,T.size,Fintype.card_fin]

omit [NeZero d] in
theorem tower_variance [Nonempty α] (T : Ladder V h₀) (Q : Slices α T.base s) :
    (s:ℝ)^2 ≤ 2 * N * variance (T.create Q) := by
  have hc : 0 < (Fintype.card α:ℝ) := by positivity
  have hdim : (Fintype.card α:ℝ) = ∑ j ∈ range (s+1), ((T.level j).n:ℝ) := by
    have h := trace_levels Q (fun _ => 1)
    have he : Q.diag (fun _ => ((1:ℝ):ℂ) • 1) = 1 := by
      simpa only [Slices.diag,Complex.ofReal_one,one_smul,Matrix.mul_one] using Q.complete
    rw [he,Matrix.trace_one] at h
    simpa only [one_mul,Ladder.base,Fintype.card_fin,Complex.ofReal_sum,Complex.ofReal_natCast,
      Complex.re_sum,Complex.natCast_re] using congrArg Complex.re h
  have he := trace_variance (T.create Q)
  rw [ntr,tower_trace] at he
  have he' : (Fintype.card α:ℝ)⁻¹ *
      (∑ j ∈ range (s+1), levelCas j h₀ * ((T.level j).n:ℝ)) = N * variance (T.create Q) := by
    exact Complex.ofReal_injective (by rw [Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_natCast,he])
  rw [mul_assoc,← he',mul_left_comm 2,le_inv_mul_iff₀ hc,mul_comm (Fintype.card α:ℝ)]
  have hl := level_mean T.pos T.toTower.monotone s
  rw [← hdim] at hl
  exact hl

omit [NeZero d] in
theorem register_variance (T : Ladder V h₀) (s : ℕ) :
    (s:ℝ)^2 ≤ 2*N*variance (T.register s) :=
  tower_variance T (T.slices s)

theorem generated_variance {L J : Type} [Fintype L] [Fintype J]
    {U : RootBasis V L J} {ρ θ ν τ : L → ℝ} {C : ShortRoot.Chain U ρ θ ν τ h₀}
    {T : Tower V h₀} (_hg : C.Generated T) (hv : 0 < V.cT) (s : ℕ) :
    (s:ℝ)^2 ≤ 2*N*variance ((T.ladder hv).register s) :=
  register_variance (T.ladder hv) s

end Kpz.ThermalRegister.Response
