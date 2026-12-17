import Kpz.ModeExclusion.PulseAccuracy
import Mathlib.MeasureTheory.Integral.Average

/-!
# A single sample testing all spin components

The same sample controls the scalar displacement and the dynamical
spin tests. Multiplying the squared errors by s⁶⁵/N² puts all terms
at order 1/s.
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ} {c : Cutoff} {J : ℕ}

open Kpz.ModeExclusion.Poisson Kpz.Fibre
open RectangleModule Kpz.Rows Kpz.Setting
set_option maxRecDepth 4096
variable [NeZero d] [NeZero (d-1)] {hS : IsDefiningSU S}
  {a b₀ : ℕ} {hb : UniformBounds c d B} {hs : 4 < s}

open Microscopic
variable {P w L M : ℕ}


lemma sample_select {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {Y Z : Fin n → Ω → ℝ} {w p q : ℝ}
    (hw : 0 ≤ w) (hx : ∀ x, 0 ≤ X x) (hy : ∀ i x, 0 ≤ Y i x) (hz : ∀ i x, 0 ≤ Z i x)
    (hX : Integrable X μ) (hY : ∀ i, Integrable (Y i) μ) (hZ : ∀ i, Integrable (Z i) μ)
    (h₁ : (∫ x, X x ∂μ) ≤ p)
    (h₂ : ∀ i, (∫ x, Y i x ∂μ) ≤ q)
    (h₃ : ∀ i, (∫ x, Z i x ∂μ) ≤ q) :
    ∃ x, X x ≤ p+w*(n*(q+q)) ∧
      ∀ i, w*Y i x ≤ p+w*(n*(q+q)) ∧ w*Z i x ≤ p+w*(n*(q+q)) := by
  have h := integrable_finsetSum Finset.univ (fun i _ => (hY i).add (hZ i))
  obtain ⟨x,hx'⟩ := exists_le_integral (hX.add (h.const_mul w))
  have h' : X x + w*(∑ i, (Y i x + Z i x)) ≤ p+w*(n*(q+q)) := by
    refine hx'.trans ?_
    change ∫ a, X a + w*(∑ i, (Y i + Z i) a) ∂μ ≤ _
    rw [integral_add hX (h.const_mul w),integral_const_mul,
      integral_finsetSum _ (fun i _ => (hY i).add (hZ i))]
    refine add_le_add h₁ (mul_le_mul_of_nonneg_left ?_ hw)
    refine le_trans (b := ∑ _i : Fin n, (q+q)) (Finset.sum_le_sum (fun i _ => ?_)) (by simp [nsmul_eq_mul,mul_add])
    simp only [Pi.add_apply]
    rw [integral_add (hY i) (hZ i)]
    exact add_le_add (h₂ i) (h₃ i)
  have ht (i) (_ : i ∈ Finset.univ) := add_nonneg (hy i x) (hz i x)
  refine ⟨x,(le_add_of_nonneg_right (mul_nonneg hw (Finset.sum_nonneg ht))).trans h',fun i => ?_⟩
  have hj := (mul_le_mul_of_nonneg_left (Finset.single_le_sum ht (Finset.mem_univ i)) hw).trans
    ((le_add_of_nonneg_left (hx x)).trans h')
  exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hz i x)) hw).trans hj,
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hy i x)) hw).trans hj⟩

lemma motion_integrable (hS : IsDefiningSU S) (hb : UniformBounds c d B)
    (hs : 4 < s) (N t : ℝ) (Y : Hs d) :
    let ρ := spinLaw d hb.one s t
    Integrable ((ensemble hS c hs N t).motion N t Y) (sampleLaw ρ.mass ρ.normalize) := by
  intro ρ
  let F := ensemble hS c hs N t
  have hm : F.MeasurableFields := spinWord_measurable hS c (by positivity) N t
  have h₁ : Measurable (F.motion N t Y) := by
    refine measurable_from_prod_countable_right fun j => ?_
    exact (stronglyMeasurable_const.sub (hm.action Y j)).norm.measurable.pow_const (2:ℕ)
  refine (integrable_const ((‖Y‖+‖Y‖)^2)).mono' h₁.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Collection.motion,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  rw [(F.valid_word _).regular.norm_eq]
  exact le_of_eq (congrArg (·+‖Y‖) ((Regular.dynamics (swapBond d) (N^3*t)).norm_eq Y))

omit [NeZero d] [NeZero (d-1)] in
lemma choice_cost (S : Kpz.LaxFamily.Setting n d)
    {u C : ℝ} (hs : 4 < s) (hn : 0 < N) (hk : N^2/k ≤ 4*u) :
    C/s + s^65/N^2 * (n*(testBound S s N k + testBound S s N k)) ≤
      (C+64*n*S.V.cT*u)/s := by
  have hc := S.cV_pos
  rw [add_div, testBound]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ s^65/N^2 * (n*(8*S.V.cT*N^2*(s^66)⁻¹*(4*u)+8*S.V.cT*N^2*(s^66)⁻¹*(4*u))) := by
      gcongr
    _ = _ := by field_simp;ring

omit [NeZero d] [NeZero (d-1)] in
lemma choice_scale {C y : ℝ} (hs : 4 < s) (hn : 0 < N)
    (h : s^65/N^2*y^2 ≤ C/s) : y ≤ √C*N/s^33 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (le_abs_self _) (b:=|y*s^33|)
  rw [←Real.sqrt_sq_eq_abs,←Real.sqrt_sq hn.le,←Real.sqrt_mul (by
    have hc : 0 ≤ C/s := (show 0 ≤ s^65/N^2*y^2 by positivity).trans h
    simpa using (le_div_iff₀ (by positivity : 0 < s)).mp hc)]
  apply Real.sqrt_le_sqrt
  field_simp at h
  rw [mul_pow,←pow_mul]
  rw [mul_comm (y^2),mul_comm C]
  exact h

end Kpz.ModeExclusion.Quantum
