import Kpz.Profile.ScatterGaugeSimultaneous

/-!
# Removing the spectral denominator

The inverse row denominator has modulus at most one. Its real and
imaginary parts can therefore serve as two choices of weights for the
same variance inequality. The error in the deterministic part is
quadratic in the momentum chord.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation Real

variable {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {D B ρ : ℝ} {x : Fin m → α → Mark d} {c : Fin m → α → ℝ}
  {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ)

namespace Scales

def inverseFactor (p : ℝ) (a : Mark d) :=
  (momentumFactor (markDenom a) (Abel.phase p))⁻¹

lemma factor_bound (p : ℝ) (a : Mark d) : ‖inverseFactor p a‖ ≤ 1 := by
  rw [inverseFactor,norm_inv]
  exact inv_le_one_of_one_le₀ (real_factor_lower (mark_denom_ge a) (Abel.phase_norm _))

lemma factor_unit (p : ℝ) (a : Mark d) :
    inverseFactor p a * momentumFactor (markDenom a) (Abel.phase p) = 1 := by
  apply inv_mul_cancel₀
  exact norm_pos_iff.mp (zero_lt_one.trans_le (real_factor_lower
    (mark_denom_ge a) (Abel.phase_norm _)))

lemma factor_difference (p : ℝ) (a : Mark d) :
    ‖(inverseFactor p a - 1)*(1-Abel.phase p)‖ ≤ markDenom a * Dk p^2 := by
  let W := markDenom a
  let A := inverseFactor p a
  let e := Abel.phase p
  have he : A - 1 = A * (((1-W:ℝ):ℂ)) * (1-e) := by
    have hm : A * (e + (1-e)*(W:ℂ)) = 1 := factor_unit _ _
    push_cast
    linear_combination hm
  have hw : 1 ≤ W := mark_denom_ge a
  rw [he,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hw),Abel.phase_gap]
  rw [sq,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Dk_nonneg _)) (Dk_nonneg _)
  exact (mul_le_of_le_one_left (by linarith : 0 ≤ -(1-W)) (factor_bound p a)).trans
    (by unfold W; linarith)

lemma adjusted (h : Scales x c D B ρ) (f : Mark d → ℝ) (hf : ∀ a, |f a| ≤ 1) :
    Scales x (fun i j => c i j * f (x i j)) D B ρ where
  __ := h
  variation := by
    intro i
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (h.variation i)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

def inPhase (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) (p : ℝ) :=
  fun i j => c i j * (inverseFactor p (x i j)).re

def quadrature (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) (p : ℝ) :=
  fun i j => c i j * (inverseFactor p (x i j)).im

lemma inPhase_ok (h : Scales x c D B ρ) (p : ℝ) : Scales x (inPhase x c p) D B ρ :=
  h.adjusted _ fun a => (Complex.abs_re_le_norm _).trans (factor_bound p a)

lemma quadrature_ok (h : Scales x c D B ρ) (p : ℝ) : Scales x (quadrature x c p) D B ρ :=
  h.adjusted _ fun a => (Complex.abs_im_le_norm _).trans (factor_bound p a)

def raw (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) (p : ℝ × Ω) :=
  ∑ i, ∑ j, (c i j:ℂ)*((markVariance (x i j):ℂ)⁻¹ * (1-J.F p (x i j).1 (x i j).2)
    - (1-Abel.phase p.1))

def offset (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) (p : ℝ) :=
  ∑ i, ∑ j, (c i j:ℂ)*((inverseFactor p (x i j) - 1)*(1-Abel.phase p))

lemma raw_eq (x : Fin m → α → Mark d) (c : Fin m → α → ℝ) (p : ℝ × Ω) :
    raw J x c p =
      totalDeviation J x (inPhase x c p.1) p +
      Complex.I * totalDeviation J x (quadrature x c p.1) p + offset x c p.1 := by
  simp only [raw,totalDeviation,inPhase,quadrature,offset,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let a := x i j
  have hv := Complex.re_add_im (inverseFactor p.1 a)
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  calc
    _ = (c i j:ℂ)*(inverseFactor p.1 a*deviation J a p) +
        (c i j:ℂ)*((inverseFactor p.1 a-1)*(1-Abel.phase p.1)) := by
      unfold deviation
      linear_combination -(c i j:ℂ)*(markVariance a:ℂ)⁻¹*(1-J.F p a.1 a.2)*
        factor_unit p.1 a
    _ = _ := by
      dsimp [a] at *
      linear_combination -(c i j:ℂ)*deviation J (x i j) p*hv

lemma offset_bound {U : ℝ} (h : Scales x c D B ρ) (hU : 0 ≤ U)
    (hw : ∀ i j, markDenom (x i j) ≤ U) (p : ℝ) :
    ‖offset x c p‖ ≤ m*B*U*Dk p^2 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin m, B*(U*Dk p^2) := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.variation i) (by positivity))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((factor_difference p _).trans
        (mul_le_mul_of_nonneg_right (hw i j) (sq_nonneg _))) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end Scales
end Kpz.Profile.Cut.Contact
