module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Differentiating the invariant projection moment

We use the selected mass S, one real component H of a mixed product,
and the difference Y of two squared coordinate lengths. Rotations
preserve the integral of S^p H, so its derivative integrates to zero.
The estimates below justify differentiation for all integer powers.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

private def selected (s h y t : ℝ) := s + 2*cos t*sin t*h + sin t^2*y

private def product (h y t : ℝ) := (cos t^2 - sin t^2)*h + cos t*sin t*y

private def speed (h y t : ℝ) := -4*cos t*sin t*h + (cos t^2 - sin t^2)*y

private def value (p : ℕ) (s h y t : ℝ) :=
  selected s h y t ^ p * product h y t

private def tangent (p : ℕ) (s h y t : ℝ) :=
  (p:ℝ)*selected s h y t^(p-1)*(2*product h y t)*product h y t +
    selected s h y t^p * speed h y t

private lemma derivative (p : ℕ) (s h y t : ℝ) :
    HasDerivAt (value p s h y) (tangent p s h y t) t := by
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have h1 : HasDerivAt (selected s h y) (2*product h y t) t := by
    convert (((hc.const_mul 2).mul hs).mul_const h).const_add s |>.add
      ((hs.pow 2).mul_const y) using 1
    · rfl
    unfold product
    ring
  have h2 : HasDerivAt (product h y) (speed h y t) t := by
    convert (((hc.pow 2).sub (hs.pow 2)).mul_const h).add ((hc.mul hs).mul_const y) using 1
    · rfl
    unfold speed
    ring
  exact (h1.pow p).mul h2

private lemma sizes {s h y : ℝ} (hs : |s| ≤ 1) (hh : |h| ≤ 1) (hy : |y| ≤ 1)
    (t : ℝ) : |selected s h y t| ≤ 4 ∧ |product h y t| ≤ 3 ∧ |speed h y t| ≤ 6 := by
  have ht := Real.abs_sin_le_one t
  have hc := Real.abs_cos_le_one t
  have hq : |cos t^2 - sin t^2| ≤ 2 := by
    apply (abs_sub _ _).trans
    rw [abs_pow,abs_pow]
    linarith only [pow_le_one₀ (n:=2) (abs_nonneg _) hc,pow_le_one₀ (n:=2) (abs_nonneg _) ht]
  refine ⟨?_,?_,?_⟩
  · unfold selected
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine le_trans (b:=(1+2*1*1*1+1^2*1 : ℝ)) ?_ (by norm_num)
    gcongr
  · unfold product
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    refine le_trans (b:=(2*1+1*1*1 : ℝ)) ?_ (by norm_num)
    gcongr
  unfold speed
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine le_trans (b:=(4*1*1*1+2*1 : ℝ)) ?_ (by norm_num)
  gcongr

private lemma tangent_bound (p : ℕ) {s h y : ℝ}
    (hs : |s| ≤ 1) (hh : |h| ≤ 1) (hy : |y| ≤ 1) (t : ℝ) :
    ‖tangent p s h y t‖ ≤ (p:ℝ)*4^(p-1)*(2*3)*3 + 4^p*6 := by
  obtain ⟨h1,h2,h3⟩ := sizes hs hh hy t
  rw [Real.norm_eq_abs]
  unfold tangent
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2),Nat.abs_cast]
  gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S H Y : Ω → ℝ}

theorem invariant (p : ℕ) (hm : Measurable S) (hn : Measurable H) (ho : Measurable Y)
    (hb : ∀ᵐ ω ∂μ, |S ω| ≤ 1 ∧ |H ω| ≤ 1 ∧ |Y ω| ≤ 1)
    (hi : ∀ t : ℝ,
      (∫ ω, (S ω + 2*cos t*sin t*H ω + sin t^2*Y ω)^p *
        ((cos t^2-sin t^2)*H ω + cos t*sin t*Y ω) ∂μ) =
      ∫ ω, (S ω)^p * H ω ∂μ) :
    Integrable (fun ω => 2*p*(S ω)^(p-1)*(H ω)^2 + (S ω)^p * Y ω) μ ∧
    (∫ ω, 2*p*(S ω)^(p-1)*(H ω)^2 + (S ω)^p * Y ω ∂μ) = 0 := by
  let F t ω := value p (S ω) (H ω) (Y ω) t
  let G t ω := tangent p (S ω) (H ω) (Y ω) t
  have hm' (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    unfold F value product selected
    fun_prop
  have hf : Integrable (F 0) μ := by
    refine (integrable_const (1:ℝ)).mono' (hm' _) ?_
    filter_upwards [hb] with ω hω
    simp only [F,value,selected,product,sin_zero,cos_zero,one_pow,zero_pow (by decide : 2 ≠ 0),
      one_mul,mul_zero,zero_mul,add_zero,sub_zero,Real.norm_eq_abs,abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hω.1)).trans hω.2.1
  have hg : AEStronglyMeasurable (G 0) μ := by
    unfold G tangent selected product speed
    fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) Filter.univ_mem (Filter.Eventually.of_forall hm') hf hg
    (hb.mono fun _ h _ _ => tangent_bound p h.1 h.2.1 h.2.2 _)
    (integrable_const _) (Filter.Eventually.of_forall fun _ _ _ => derivative _ _ _ _ _)
  have he : (fun t => ∫ ω, F t ω ∂μ) = fun _ => ∫ ω, (S ω)^p*H ω ∂μ := funext hi
  have hzero := hd.2
  rw [he] at hzero
  have hG : G 0 = fun ω => 2*p*(S ω)^(p-1)*(H ω)^2 + (S ω)^p * Y ω := by
    ext ω
    simp [G,tangent,selected,product,speed]
    ring
  rw [← hG]
  exact ⟨hd.1,hzero.unique (hasDerivAt_const _ _)⟩

end Kpz.Profile.UniformColour.Certificate.Square.Rotation

