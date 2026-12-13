module

public import Kpz.Profile.WaveMomentumSources

/-!
# The part of the smoothing comparison outside the splitting disk

The first coordinate in the half-plane is the distance to its boundary.
The exterior test is supported in a thin strip of width e outside a
disk of radius R. Its first mean follows from the single-point estimate
for the field. No differentiability of the random field is used.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    {A B e R : ℝ} {ψ : ℝ × ℝ → ℝ} {G : Ω → ℝ × ℝ → ℝ}

def radius (z : ℝ × ℝ) := √(z.1^2 + z.2^2)

lemma vertical_le_radius (z : ℝ × ℝ) : |z.2| ≤ radius z := by
  unfold radius
  rw [Real.le_sqrt (by positivity) (by positivity),sq_abs]
  exact le_add_of_nonneg_left (by positivity)

private def stripMajorant (e R : ℝ) (z : ℝ × ℝ) :=
  (Ioc 0 e).indicator (1 : ℝ → ℝ) z.1 * (1/(R+|z.2|)^2)

private lemma stripMajorant_integral (he : 0 < e) (hr : 0 < R) :
    (∫ z, stripMajorant e R z ∂volume.prod volume) = e*(2/R) := by
  unfold stripMajorant
  rw [integral_prod_mul ((Ioc 0 e).indicator (1 : ℝ → ℝ)) (fun v : ℝ => 1/(R+|v|)^2),
    integral_indicator_one measurableSet_Ioc,volume_real_Ioc,strip_integral hr,sub_zero,
    max_eq_left he.le]

/-- The combined size condition includes the first derivative. -/
structure Exterior (e R A : ℝ) (ψ : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable ψ
  support : ∀ z, ψ z ≠ 0 → z.1 ∈ Ioc 0 e ∧ R ≤ radius z
  size : ∀ z, ψ z ≠ 0 → |ψ z| ≤ A*(1/(radius z)^4 + 1/(radius z)^5)

namespace Exterior

private lemma weight {z : ℝ × ℝ} (h : Exterior e R A ψ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hr : 0 < R) (hz : ψ z ≠ 0) :
    |ψ z| * (B*z.1*radius z) ≤
      4*A*B*e*(1/R+1/R^2)*stripMajorant e R z := by
  obtain ⟨⟨hy,hy'⟩,hs⟩ := h.support z hz
  have hp : 0 < radius z := hr.trans_le hs
  have he := hy.trans_le hy'
  have hu : R+|z.2| ≤ 2*radius z := by linarith only [hs,vertical_le_radius z]
  have hq : 1/(radius z)^2 ≤ 4/(R+|z.2|)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ R+|z.2|) hu 2]
  calc
    _ ≤ A*(1/(radius z)^4 + 1/(radius z)^5) * (B*z.1*radius z) :=
      mul_le_mul_of_nonneg_right (h.size z hz) (by positivity)
    _ = A*B*z.1*(1/radius z+1/(radius z)^2)*(1/(radius z)^2) := by
      field_simp
    _ ≤ A*B*e*(1/R+1/R^2)*(4/(R+|z.2|)^2) := by
      apply mul_le_mul _ hq (by positivity) (by positivity)
      gcongr
    _ = _ := by
      rw [stripMajorant,Set.indicator_of_mem (show z.1 ∈ Ioc 0 e from ⟨hy,hy'⟩),Pi.one_apply]
      ring

/-- Fubini in the vertical strip costs only the geometric integral of
the exterior majorant. -/
theorem bound (h : Exterior e R A ψ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : 0 < e) (hr : 0 < R)
    (hm : Measurable (Function.uncurry G))
    (hg : ∀ z, z.1 ∈ Ioc 0 e → Integrable (fun y => G y z) ν ∧
      (∫ y, |G y z| ∂ν) ≤ B*z.1*radius z) :
    let f := fun y => ∫ z, ψ z * G y z ∂volume.prod volume
    Integrable f ν ∧ (∫ y, |f y| ∂ν) ≤ (8*A*B)*(e^2/R^2+e^2/R^3) := by
  intro f
  let C := 4*A*B*e*(1/R+1/R^2)
  have hv : Integrable (stripMajorant e R) (volume.prod volume) :=
    Integrable.of_integral_ne_zero ((stripMajorant_integral he hr).trans_ne (by positivity))
  let u := fun z y => ψ z * G y z
  have hm' : Measurable (Function.uncurry u) :=
    (h.measurable.comp measurable_fst).mul (hm.comp measurable_swap)
  have hu : ∀ z, Integrable (u z) ν ∧ (∫ y, |u z y| ∂ν) ≤ C*stripMajorant e R z := by
    intro z
    by_cases hz : ψ z = 0
    · have hs : 0 ≤ stripMajorant e R z :=
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
      simp only [u,hz,zero_mul,abs_zero,integral_zero]
      exact ⟨integrable_zero _ _ _,mul_nonneg (by unfold C; positivity : 0 ≤ C) hs⟩
    obtain ⟨hi,hb⟩ := hg z (h.support z hz).1
    refine ⟨hi.const_mul (ψ z),?_⟩
    simp only [u,abs_mul]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (h.weight hA hB hr hz)
  obtain ⟨hi,hb⟩ := integrate_bound hm' (hv.const_mul C) (.of_forall hu)
  refine ⟨hi,hb.trans_eq ?_⟩
  rw [integral_const_mul,stripMajorant_integral he hr]
  dsimp [C]
  field_simp
  ring

end Exterior
end Kpz.Profile.UniformColour.Certificate.Clock.Data
