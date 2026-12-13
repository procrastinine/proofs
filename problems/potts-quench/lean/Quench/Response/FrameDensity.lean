module

public import Quench.Response.DenseReadings

/-!
# Spectra in laboratory coordinates

The two null frequencies a,b give measured momentum a−b and measured
energy a+b+γ(a−b). The Jacobian does not depend on the drift. We prove
the change of variables for arbitrary densities, then compute the
normalization and support of the power law.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Quench

def realLab (γ : ℝ) (p : ℝ × ℝ) : Lab :=
  (p.1-p.2,p.1+p.2 + γ*(p.1-p.2))

def realNull (γ : ℝ) (q : Lab) : ℝ × ℝ := (rightEnergy γ q,leftEnergy γ q)

theorem realLab_continuous (γ : ℝ) : Continuous (realLab γ) := by unfold realLab;fun_prop

theorem realNull_continuous (γ : ℝ) : Continuous (realNull γ) := by
  unfold realNull rightEnergy leftEnergy;fun_prop

theorem realNull_realLab (γ : ℝ) (p : ℝ × ℝ) : realNull γ (realLab γ p) = p := by
  ext <;> simp only [realNull,realLab,rightEnergy,leftEnergy] <;> ring

theorem realLab_realNull (γ : ℝ) (q : Lab) : realLab γ (realNull γ q) = q := by
  ext <;> simp only [realNull,realLab,rightEnergy,leftEnergy] <;> ring

theorem realLab_volume (γ : ℝ) :
    (volume : Measure (ℝ × ℝ)).map (realLab γ) = ENNReal.ofReal (1/2) • volume := by
  let m := (volume : Measure ℝ)
  let shear (p b : ℝ) := (1+γ)*p + 2*b
  have hs (p : ℝ) : m.map (shear p) = ENNReal.ofReal (1/2) • m := by
    have he : shear p = (fun b => (1+γ)*p+b) ∘ (fun b : ℝ => (2:ℝ) • b) := rfl
    rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul m (by norm_num : (2:ℝ) ≠ 0),
      Measure.map_smul _ (by fun_prop),map_add_left_eq_self]
    simp [Module.finrank_self,one_div]
  have hm : MeasurePreserving (fun z : ℝ × ℝ => (z.1,shear z.1 z.2)) (m.prod m)
      (m.prod (ENNReal.ofReal (1/2) • m)) :=
    (MeasurePreserving.id m).skew_product (g := shear)
      (by unfold Function.uncurry shear;fun_prop) (ae_of_all _ hs)
  have hp := Measure.measurePreserving_swap.comp (measurePreserving_prod_sub_swap m m)
  have he := (hm.comp hp).map_eq
  rw [Measure.prod_smul_right] at he
  refine Eq.trans ?_ he
  apply Measure.map_congr
  refine ae_of_all _ fun z => ?_
  ext <;> simp only [Function.comp_apply,Prod.swap,realLab,shear]
  ring

theorem realLab_density (γ : ℝ) {F : ℝ × ℝ → ℝ≥0∞} (hf : Measurable F) :
    (volume.withDensity F).map (realLab γ) =
      ENNReal.ofReal (1/2) • volume.withDensity (F ∘ realNull γ) := by
  rw [← withDensity_smul_measure,← realLab_volume γ]
  have hm := (realLab_continuous γ).measurable
  ext S hs
  rw [Measure.map_apply hm hs,withDensity_apply _ (hm hs),withDensity_apply _ hs,
    setLIntegral_map hs (hf.comp (realNull_continuous _).measurable) hm]
  simp only [Function.comp_apply,realNull_realLab]

def positivePower (x : ℝ) : ℝ → ℝ≥0∞ := (Ioi (0:ℝ)).indicator (powerDensity x)

theorem nullPower_density (x : ℝ) : nullPower x = volume.withDensity (positivePower x) := by
  rw [positivePower,withDensity_indicator measurableSet_Ioi,nullPower]

theorem powerSpectrum_density (x : ℝ) :
    (nullPower x).prod (nullPower x) = volume.withDensity
      (fun z => positivePower x z.1 * positivePower x z.2) := by
  have h : Measurable (positivePower x) := (powerDensity_measurable x).indicator measurableSet_Ioi
  rw [nullPower_density,prod_withDensity h h]
  rfl

theorem continuum_null_density (γ x A : ℝ) :
    continuum γ x A = ENNReal.ofReal A • ENNReal.ofReal (1/2) • volume.withDensity
      (fun q => positivePower x (rightEnergy γ q) * positivePower x (leftEnergy γ q)) := by
  have h : Measurable (positivePower x) := (powerDensity_measurable x).indicator measurableSet_Ioi
  rw [continuum,Measure.map_smul _ (laboratory_continuous _).aemeasurable,powerSpectrum,
    Measure.map_map (laboratory_continuous _).measurable toCone_measurable]
  have he : laboratory γ ∘ toCone =ᵐ[(nullPower x).prod (nullPower x)] realLab γ := by
    filter_upwards [power_quadrant x] with p hp
    simp only [Function.comp_apply,toCone,laboratory,momentum,realLab,
      Real.coe_toNNReal _ hp.1.le,Real.coe_toNNReal _ hp.2.le]
  rw [Measure.map_congr he,powerSpectrum_density,realLab_density γ
    (F := fun z => positivePower x z.1 * positivePower x z.2) ((h.comp measurable_fst).mul (h.comp measurable_snd))]
  rfl

def strictCone (γ : ℝ) : Set Lab := {q | |q.1| < q.2 - γ*q.1}

def labDensity (γ x A : ℝ) (q : Lab) : ℝ≥0∞ :=
  (strictCone γ).indicator (fun z => ENNReal.ofReal
    (A * spectralAmplitude x / (2*Real.pi) * ((z.2-γ*z.1)^2 - z.1^2)^(x-1))) q

theorem strictCone_iff (γ : ℝ) (q : Lab) :
    q ∈ strictCone γ ↔ 0 < rightEnergy γ q ∧ 0 < leftEnergy γ q := by
  simp only [strictCone,mem_ofPred_eq,abs_lt,rightEnergy,leftEnergy]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem labDensity_measurable (γ x A : ℝ) : Measurable (labDensity γ x A) := by
  refine Measurable.indicator (by fun_prop) (measurableSet_lt ?_ ?_)
  all_goals fun_prop

theorem labDensity_null (γ : ℝ) {x A : ℝ} (hx : 0 < x) (hA : 0 ≤ A) (q : Lab) :
    labDensity γ x A q = ENNReal.ofReal A * (ENNReal.ofReal (1/2) *
      (positivePower x (rightEnergy γ q) * positivePower x (leftEnergy γ q))) := by
  by_cases h : q ∈ strictCone γ
  · obtain ⟨ha,hb⟩ := (strictCone_iff γ q).mp h
    have hg := Real.Gamma_pos_of_pos hx
    have hp := Real.pi_pos
    rw [labDensity,indicator_of_mem h,positivePower,indicator_of_mem (mem_Ioi.mpr ha),
      indicator_of_mem (mem_Ioi.mpr hb),powerDensity,powerDensity,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hA]
    have he : (q.2-γ*q.1)^2 - q.1^2 = 4 * (rightEnergy γ q * leftEnergy γ q) := by
      unfold rightEnergy leftEnergy; ring
    rw [spectralAmplitude,he,Real.mul_rpow (by norm_num) (mul_nonneg ha.le hb.le),
      Real.mul_rpow ha.le hb.le, show 1-x = -(x-1) by ring,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
    congr 1
    have hn := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) (x-1)
    field_simp
  · rw [labDensity,indicator_of_notMem h,positivePower]
    rw [strictCone_iff] at h
    by_cases ha : 0 < rightEnergy γ q
    · simp [not_and.mp h ha]
    · simp [ha]

/-- The laboratory density includes both the Jacobian and the Fourier normalization. -/
theorem continuum_density (γ : ℝ) {x A : ℝ} (hx : 0 < x) (hA : 0 ≤ A) :
    continuum γ x A = volume.withDensity (labDensity γ x A) := by
  rw [continuum_null_density,← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  ext1 q
  exact (labDensity_null γ hx hA q).symm

end Quench
end
