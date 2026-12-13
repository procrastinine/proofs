module

public import Kpz.Profile.WaveSquareSampleCurve

/-!
# The kernel and its expectation

Taking the colour trace after conjugating the sign operator gives
the sample kernel. Taking its expectation amounts to averaging the
two-point trace before forming the divided difference.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Disk Schur Square.Cauchy

variable {n : ℕ} {A : Table n} {μ : Measure (Table n)}
  {K₀ : Op Space}

lemma sample_operator [NeZero n] (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))
    (h : A.Factorization) :
    reflect (av (rotor K₀ A)) = K₀ + Kernels.operator (sample A) := by
  rw [sample_of h,← wave_operator hk h,← loopUnit_val h,← loopUnit_inverse h]
  have he : block n K₀ = (2:ℂ) • block n (hardy K₀) - 1 := by
    calc
      _ = block n (reflect (hardy K₀)) := by rw [reflect_hardy]
      _ = _ := by
        rw [reflect,map_sub,map_one]
        congr 1
        ext i j : 1
        rw [block_entry,Matrix.smul_apply,block_entry]
        split <;> simp
  rw [he,mul_sub,mul_one,sub_mul,mul_smul_comm,smul_mul_assoc,Units.inv_mul,
    map_sub,map_smul,av_one]
  rfl

variable [IsProbabilityMeasure μ] (h : Local μ) (hf : ∀ᵐ A ∂μ, A.Factorization)

include h hf in
lemma sample_mean :
    (∫ A, sample A ∂μ) = Circle.correction (h.analytic hf 1) := by
  have hi (x y : Point) :
      Integrable (Table.observation 1 (mode 1 x,mode 1 y)) μ := by
    obtain ⟨M,hM,he⟩ := (band_bound h).bound
    exact hM.mono' (Table.observation_continuous _ _).aestronglyMeasurable
      (he.mono fun A hA => hA _ ⟨active_norm _ _,by rw [active_norm]; norm_num,
        by rw [active_norm]; norm_num⟩)
  have he (x y : Point) :
      (∫ A, Table.observation 1 (mode 1 x,mode 1 y) A ∂μ) =
        kernelMean μ (Table.loop 1) (mode 1 x,mode 1 y) := by
    apply integral_congr_ae
    filter_upwards [hf] with A hA
    rw [Table.observation,← hA.back]
  apply Kernels.unique
  intro x y
  rw [correction_value,ContinuousMap.integral_apply (sample_integrable h hf),
    ← integral_const_mul,← he,← he,← integral_sub (hi x y) (hi x x),← integral_const_mul]
  exact integral_congr_ae (hf.mono fun _ hA => sample_value hA x y)

include h hf in
lemma rotor_mean [NeZero n] (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i)) :
    (∫ A, reflect (av (rotor K₀ A)) ∂μ) =
      K₀ + Kernels.operator (Circle.correction (h.analytic hf 1)) := by
  rw [← sample_mean h hf,← Kernels.operator.integral_comp_comm (sample_integrable h hf)]
  have hi := Kernels.operator.integrable_comp (sample_integrable h hf)
  rw [show K₀ + _ = (∫ _ : Table n, K₀ ∂μ) + ∫ A, Kernels.operator (sample A) ∂μ by
    rw [integral_const]; simp,← integral_add (integrable_const _) hi]
  exact integral_congr_ae (hf.mono fun _ hA => sample_operator hk hA)

def residual (c : Kernels) (A : Table n) := Kernels.lift (sample A - c)

include h hf in
lemma residual_integrable (c : Kernels) : Integrable (residual (n:=n) c) μ :=
  Kernels.lift.integrable_comp ((sample_integrable h hf).sub' (integrable_const c))

include h hf in
lemma residual_mean :
    (∫ A, residual (Circle.correction (h.analytic hf 1)) A ∂μ) = 0 := by
  let c := Circle.correction (h.analytic hf 1)
  have hi := (sample_integrable h hf).sub' (integrable_const c)
  change (∫ A, Kernels.lift (sample A - c) ∂μ) = 0
  rw [Kernels.lift.integral_comp_comm hi,integral_sub (sample_integrable h hf) (integrable_const _),
    sample_mean h hf,integral_const]
  simp [c]

include h hf in
lemma residual_square (c : Kernels) :
    Integrable (fun A => ‖residual c A‖^2) μ := by
  refine (((sample_square h hf).add (integrable_const (‖c‖^2))).const_mul 2).mono'
    ((residual_integrable h hf c).aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with A
  change ‖‖Kernels.lift (sample A - c)‖^2‖ ≤ 2 * (‖sample A‖^2 + ‖c‖^2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) ((Kernels.bound _).trans (norm_sub_le _ _)) 2).trans
  nlinarith [sq_nonneg (‖sample A‖ - ‖c‖)]

end Kpz.Profile.UniformColour.Certificate.Square.Circle

