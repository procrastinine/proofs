import Kpz.Profile.ScatterGaugeNeighbours

/-!
# A power bound independent of the lattice scale

The induction stops at the first reciprocal cutoff whose comparison
scale overtakes the lattice scale. Every previous step compares two
Poisson laws at their common reference scale. Both signed coordinates
may vary, with a slowly growing bound on their size.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Cut.JointRows
open Scatter Scatter.Cell Gauge

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N x t k K B R H L δ u v A : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]
variable {C : Cutoff} [NeZero (d-1)] (J : JointRows hS q Q κ)

variable {J} {hb : UniformBounds C d B} {M : ℝ}

namespace VectorTheory

variable (h : J.VectorTheory hb H δ A)
include h

theorem window_bound (hu : 4 < u) (hn : u^A ≤ N) (hL : 1 ≤ L)
    (hx : 1+|x|+|t| ≤ L*u^(1/32:ℝ)) :
    J.windowCost hb (inv_pos.mpr (by linarith : 0 < u)) N x t ≤
      1024*windowRemainder A H L * u^(-(1/3:ℝ)) := by
  have hr := remainder_positive h.power.growth h.one hL
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (N/u) (by norm_num : (1:ℝ) < 2)
  have he := ((div_lt_iff₀ (by linarith : 0 < u)).mp hk).le
  clear hk
  induction k generalizing u x t with
  | zero =>
    rw [pow_zero,one_mul] at he
    linarith [h.power.large hu hn]
  | succ k ih =>
    have h₀ : u ≤ 2*u := by linarith
    have h₁ : 0 < u := by linarith
    by_cases he' : (2*u)^A ≤ N
    · have hx' : 1+|-x|+|-t| ≤ L*(2*u)^(1/32:ℝ) := by
        rw [abs_neg,abs_neg]
        exact hx.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow h₁.le h₀ (by norm_num)) (by linarith))
      rw [pow_succ,mul_assoc] at he
      have hb' := ih (by linarith : 4 < 2*u) he' hx' he
      have hsplit := (h.splitting hu hn h₀ le_rfl hL hx).2
      have hstep := h.neighbours hu hn h₀ le_rfl hL hx
      have hratio := mul_le_mul_of_nonneg_left (decay_ratio h₁) hr.le
      linarith only [hb',hsplit,hstep,hratio,
        mul_pos hr (Real.rpow_pos_of_pos h₁ (-(1/3:ℝ)))]
    exact (h.direct hu hn le_rfl h₀ hL (not_le.mp he').le hx).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma cutoff (he : 0 < ε) (hu : ε < 1/4) (hn : ε^(-A) ≤ N)
    (hL : 1 ≤ L) (hx : 1+|x|+|t| ≤ L*ε^(-(1/32:ℝ))) :
    J.windowCost hb he N x t ≤ 1024*windowRemainder A H L * ε^(1/3:ℝ) := by
  have h₁ : 4 < ε⁻¹ := by
    rw [←one_div,lt_div_iff₀ he]
    linarith
  rw [Real.rpow_neg_eq_inv_rpow] at hn hx
  have h₂ := h.window_bound h₁ hn hL hx
  simpa only [Real.rpow_neg_eq_inv_rpow,inv_inv] using h₂

theorem at_cutoff (he : 0 < ε) (hu : ε < 1/4) (hn : ε^(-A) ≤ N)
    (hL : 1 ≤ L) (hx : 1+|x|+|t| ≤ L*ε^(-(1/32:ℝ))) :
    ∃ w : Cell.Window C d B ε N, J.VectorBound C
      (w.distribution Q zero_lt_one (le_refl (16*d*B)) x t)
      (1024*windowRemainder A H L * ε^(1/3:ℝ)) := by
  have h₁ : 4 < ε⁻¹ := by
    rw [←one_div,lt_div_iff₀ he]
    linarith
  have hn' := hn
  rw [Real.rpow_neg_eq_inv_rpow] at hn'
  have hm := h.power.wide h₁ hn' (inv_pos.mpr he) (by linarith)
  rw [inv_inv] at hm
  have hs := h.scales _ h₁ _ hn'
  exact ⟨hs.window he hu hm,hs.conclusion he hu hm (h.cutoff he hu hn hL hx) le_rfl zero_lt_one⟩

end VectorTheory

def VectorApproximation (C : Cutoff) (B M A D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/4 → ∀ N : ℝ, ε^(-A) ≤ N →
    ∀ x t : ℝ, |x| ≤ M*ε^(-(1/32:ℝ)) → |t| ≤ M*ε^(-(1/32:ℝ)) →
      ∃ w : Cell.Window C d B ε N,
        J.VectorBound C (w.distribution Q zero_lt_one (le_refl (16*d*B)) x t)
          (D*ε^(1/3:ℝ))

theorem DerivativeEstimate.vectors (h : J.DerivativeEstimate C)
    (hb : UniformBounds C d B) (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℝ, 0 ≤ M → ∃ D : ℝ, 0 < D ∧ J.VectorApproximation C B M A D := by
  obtain ⟨H,δ,A,h⟩ := h.theory hb hh ht hq
  refine ⟨A,by linarith [h.power.growth],?_⟩
  intro M hM
  have hL : 1 ≤ 1+2*M := by linarith
  have hp := remainder_positive h.power.growth h.one hL
  refine ⟨1024*windowRemainder A H (1+2*M),by positivity,?_⟩
  intro ε he hu N hn x t hx ht
  apply h.at_cutoff he hu hn hL
  have h₁ : 1 ≤ ε^(-(1/32:ℝ)) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact one_le_rpow (one_le_inv₀ he |>.mpr (by linarith)) (by norm_num)
  linarith only [h₁,hx,ht]

end Kpz.Profile.Cut.JointRows
