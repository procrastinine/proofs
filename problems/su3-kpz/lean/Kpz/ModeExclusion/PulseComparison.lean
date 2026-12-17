import Kpz.ModeExclusion.PulseShifted

/-!
# Comparison of cosine-weighted costs at two lattice resolutions

The two input comparisons use the same functions of the translating
distance at both resolutions. Only the cost of a pure translation
needs a separate upper bound.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}

structure AngularComparison (J : JointRows hS q Q κ) (N : ℝ) (f : ℝ × Ω → ℂ)
    (X Y : ℝ → ℝ) (a b : ℝ) : Prop where
  scale : 0 < N
  positive : 0 < a
  mixed : ∀ x, |x| ≤ 1 →
    Integrable (deviation (J.dynamics N x 0 * f)) (brillouin ⊗ₘ κ) ∧
    |expense κ N (J.dynamics N x 0 * f) - X x| ≤ a*expense κ N (J.dynamics N x 0 * f)+b
  bare : ∀ x, |x| ≤ 1 →
    |expense κ N (J.dynamics N x 0) - Y x| ≤ a*expense κ N (J.dynamics N x 0)+b

variable {N₀ b : ℝ} {X Y : ℝ → ℝ}

theorem AngularComparison.cosine (h : AngularComparison J N f X Y a b)
    (hx : |x| ≤ 1) :
    |weightedCost κ N (shiftCos N x) f - ((X x+X (-x))/2-Y x)| ≤
      a*weightedCost κ N (shiftCos N x) f + (24*a+2*b) := by
  obtain ⟨hp,hp'⟩ := h.mixed x hx
  obtain ⟨hm,hm'⟩ := h.mixed (-x) (by rwa [abs_neg])
  have hu := h.bare x hx
  obtain ⟨hs,hs'⟩ := spatial_expense J h.scale x
  rw [cosine_weighted J N x f hp hm hs]
  have hb : a*expense κ N (J.dynamics N x 0) ≤ a*12 := by
    refine mul_le_mul_of_nonneg_left (hs'.trans ?_) h.positive.le
    nlinarith only [sq_abs x,pow_le_pow_left₀ (abs_nonneg _) hx 2]
  rw [abs_le] at hp' hm' hu ⊢
  constructor <;> linarith only [hp'.1,hp'.2,hm'.1,hm'.2,hu.1,hu.2,hb]

theorem AngularComparison.transfer (h : AngularComparison J N f X Y a b)
    (h₀ : AngularComparison J N₀ g X Y a b) (hx : |x| ≤ 1) :
    (1-a)*weightedCost κ N (shiftCos N x) f ≤
      (1+a)*weightedCost κ N₀ (shiftCos N₀ x) g + (48*a+4*b) := by
  linarith only [(abs_le.mp (h.cosine hx)).2,(abs_le.mp (h₀.cosine hx)).1]

omit [IsMarkovKernel κ] in
theorem shifted_integrable
    (hi : Integrable (deviation f) (brillouin ⊗ₘ κ))
    (x : ℝ) :
    Integrable (fun p => shiftCos N x p.1 * deviation f p) (brillouin ⊗ₘ κ) := by
  have hm : Measurable (fun p : ℝ × Ω => shiftCos N x p.1) := by
    unfold shiftCos
    fun_prop
  refine hi.norm.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (.of_forall fun p => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)

omit [IsMarkovKernel κ] in
theorem deviation_integrable_factor
    (hf : ∀ p, ‖f p‖ ≤ 1) (hg : ∀ p, ‖g p‖ ≤ 1)
    (hj : Integrable (deviation g) (brillouin ⊗ₘ κ))
    (hk : Integrable (deviation (f*g)) (brillouin ⊗ₘ κ))
    (hm : Measurable f) :
    Integrable (deviation f) (brillouin ⊗ₘ κ) := by
  have hd : Measurable (deviation f) :=
    (measurable_const.sub (Complex.measurable_re.comp hm)).div
      ((Dk_continuous.measurable.comp measurable_fst).pow_const 2)
  refine ((hk.const_mul 17).add (hj.const_mul (17/16))).mono' hd.aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (deviation_nonnegative hf _)]
  simp only [deviation,Pi.mul_apply,Pi.add_apply]
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (loss_pair (hf p) (hg p)).2 (sq_nonneg _)

end Kpz.ModeExclusion
