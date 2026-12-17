import Kpz.ModeExclusion.Transport

/-!
# A rectangular spatial pulse

Averaging a function over two unit intervals gives the triangular
overlap as weight. This identity lets us work directly with an
integrable, possibly signed spin profile.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion



def flat : Pulse where
  μ := volume.restrict (Set.Icc (0:ℝ) 1)
  probability := ⟨by simp [Real.volume_Icc]⟩
  inside := ae_restrict_mem measurableSet_Icc
  K := 2
  nonnegative := by norm_num
  concentration := by
    intro x r hr
    refine (ENNReal.toReal_mono measure_Icc_lt_top.ne (Measure.restrict_le_self
      (μ:=volume) (s:=Set.Icc (0:ℝ) 1) (Set.Icc (x-r) (x+r)))).trans ?_
    change volume.real (Set.Icc (x-r) (x+r)) ≤ _
    rw [Real.volume_real_Icc]
    exact max_le (by linarith) (by linarith)

variable {x d : ℝ}

lemma flat_interval (hd : 0 < d) (f : ℝ → ℝ) (x v : ℝ) :
    d * ∫ u, f (x+d*(u-v)) ∂flat.μ = ∫ y in Set.Icc (x-d*v) (d+(x-d*v)), f y := by
  change d * (∫ u in Set.Icc (0:ℝ) 1, f (x+d*(u-v))) = _
  simp_rw [show ∀ u, x+d*(u-v) = d*u+(x-d*v) by intro u;ring]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_add,mul_one,mul_zero,zero_add,
    intervalIntegral.integral_of_le (by linarith),integral_Icc_eq_integral_Ioc]

lemma flat_shift (hd : 0 < d) (x y c : ℝ) :
    (∫ v, (Set.Icc (x-d*v) (d+(x-d*v))).indicator (fun _ => c) y ∂flat.μ) =
      overlap ((y-x)/d) * c := by
  let a := (x-y)/d
  have e (v : ℝ) : y ∈ Set.Icc (x-d*v) (d+(x-d*v)) ↔ v ∈ Set.Icc a (a+1) := by
    rw [Set.mem_Icc,Set.mem_Icc,← sub_le_iff_le_add (a:=v) (b:=a) (c:=1),show a = (x-y)/d from rfl,
      div_le_iff₀ hd,le_div_iff₀ hd]
    constructor <;> intro h <;> constructor <;> linarith
  have e' (v : ℝ) : (Set.Icc (x-d*v) (d+(x-d*v))).indicator (fun _ => c) y =
      (Set.Icc a (a+1)).indicator (fun _ => c) v := by simp [Set.indicator,e]
  simp_rw [e']
  change (∫ v in Set.Icc (0:ℝ) 1,
    (Set.Icc a (a+1)).indicator (fun _ => c) v) = _
  rw [setIntegral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
    show Set.Icc (0:ℝ) 1 = Set.Icc 0 (0+1) by simp,overlap_volume,show 0-a = (y-x)/d by unfold a; ring]

theorem flat_sample (hd : 0 < d) (x : ℝ) {f : ℝ → ℝ} {M : ℝ}
    (hm : Measurable f) (hf : Integrable f) (hb : ∀ z, |f z| ≤ M) :
    flat.sample x d f = ∫ y, overlap ((y-x)/d) * f y := by
  have hi : Integrable (fun z : ℝ × ℝ => f (x+d*(z.1-z.2))) (flat.μ.prod flat.μ) :=
    Integrable.of_bound (hm.comp (by fun_prop : Measurable (fun z : ℝ × ℝ =>
      x+d*(z.1-z.2)))).aestronglyMeasurable M (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      apply hb)
  let G := fun v : ℝ => (Set.Icc (x-d*v) (d+(x-d*v))).indicator f
  have hg : Integrable (Function.uncurry G) (flat.μ.prod volume) := by
    let S := {z : ℝ × ℝ | x-d*z.1 ≤ z.2 ∧ z.2 ≤ d+(x-d*z.1)}
    have hs : MeasurableSet S := (measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
    exact (hf.comp_snd flat.μ).indicator hs
  rw [Pulse.sample,integral_prod_symm _ hi,← integral_const_mul]
  simp_rw [flat_interval hd]
  have e (v : ℝ) : (∫ y in Set.Icc (x-d*v) (d+(x-d*v)), f y) = ∫ y, G v y :=
    (integral_indicator measurableSet_Icc).symm
  simp_rw [e]
  rw [integral_integral_swap hg]
  exact integral_congr_ae (Eventually.of_forall fun y => flat_shift hd x y (f y))

end Kpz.ModeExclusion
