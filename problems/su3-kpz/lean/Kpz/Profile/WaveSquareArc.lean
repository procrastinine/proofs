module

public import Kpz.Profile.WaveSquareTaylor
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Restriction of the analytic kernel to the real square

The mean-square estimate on two arcs is with respect to ordinary
Lebesgue measure in the real coordinates. Its integral has total
mass four. Applying the centre estimate in both coordinates recovers
a uniform bound on the smaller square.
-/

@[expose] public section

noncomputable section

open Real Set Metric MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square

abbrev arcMeasure : Measure ℝ := volume.restrict (Ioc (-1) 1)

def arcNorm (f : ℂ × ℂ → ℂ) (v : ℝ × ℝ) : ℝ := ‖f (v.1,v.2)‖

def arcEnergy (f : ℂ × ℂ → ℂ) : ℝ := ∫ p, arcNorm f p ^ 2 ∂arcMeasure.prod arcMeasure

/-- Control on a bidisk of radius two, used solely for Taylor remainders. -/
structure DoubleDisk (f : ℂ × ℂ → ℂ) (M : ℝ) : Prop where
  analytic : DifferentiableOn ℂ f (closedBall 0 2)
  bound : ∀ z v : ℂ, ‖z‖ ≤ 2 → ‖v‖ ≤ 2 → ‖f (z,v)‖ ≤ M

namespace DoubleDisk

variable {f : ℂ × ℂ → ℂ} {M a b A : ℝ} {n : ℕ}

private lemma in_disk {z v : ℂ} (ha : ‖z‖ ≤ 2) (hb : ‖v‖ ≤ 2) :
    (z,v) ∈ closedBall (0:ℂ × ℂ) 2 := by
  simpa only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] using And.intro ha hb

private lemma real_inside {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : ‖(t:ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_le.mpr ht).trans (by norm_num)

private lemma integrable (h : DoubleDisk f M) :
    Integrable (arcNorm f) (arcMeasure.prod arcMeasure) ∧ Integrable (fun p => arcNorm f p ^ 2) (arcMeasure.prod arcMeasure) := by
  have he : ContinuousOn (arcNorm f) ((Icc (-1:ℝ) 1) ×ˢ (Icc (-1:ℝ) 1)) := by
    apply (h.analytic.continuousOn.comp (show ContinuousOn
      (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) _ by fun_prop) _).norm
    intro p hp
    exact in_disk (real_inside hp.1) (real_inside hp.2)
  have hk : IsCompact ((Icc (-1:ℝ) 1) ×ˢ (Icc (-1:ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hs : Ioc (-1:ℝ) 1 ×ˢ Ioc (-1:ℝ) 1 ⊆ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  unfold arcMeasure
  rw [Measure.prod_restrict]
  exact ⟨(he.integrableOn_compact hk).mono_set hs,
    ((he.pow 2).integrableOn_compact hk).mono_set hs⟩

private lemma l1 (h : DoubleDisk f M) (hA : 0 < A) (he : arcEnergy f ≤ 4*A^2) :
    (∫ p, arcNorm f p ∂arcMeasure.prod arcMeasure) ≤ 4*A := by
  obtain ⟨hf,hg⟩ := h.integrable
  have hc : Integrable (fun _ : ℝ × ℝ => A^2) (arcMeasure.prod arcMeasure) := integrable_const _
  have hy := integral_mono (hf.const_mul (2*A)) (hg.add hc)
    (fun p => show 2*A*arcNorm f p ≤ arcNorm f p^2+A^2 from by
      nlinarith only [sq_nonneg (arcNorm f p-A)])
  have hm : (arcMeasure.prod arcMeasure).real univ = 4 := by
    rw [← univ_prod_univ,measureReal_prod_prod,Measure.real]
    norm_num [arcMeasure,Real.volume_Ioc]
  simp only [Pi.add_apply,integral_const_mul,integral_add hg hc,integral_const,
    smul_eq_mul,hm] at hy
  apply (mul_le_mul_iff_right₀ (show 0 < 2*A by positivity)).mp
  unfold arcEnergy at he
  linarith only [he,hy]

private lemma left (h : DoubleDisk f M) (hb : |b| ≤ 0.995) :
    DifferentiableOn ℂ (fun z => f (z,b)) (closedBall 0 2) := by
  refine h.analytic.comp (show DifferentiableOn ℂ (fun z : ℂ => (z,(b:ℂ))) (closedBall 0 2)
    by fun_prop) ?_
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  exact in_disk hz (real_inside (abs_le.mp (hb.trans (by norm_num))))

private lemma right (h : DoubleDisk f M) (ha : a ∈ Icc (-1:ℝ) 1) :
    DifferentiableOn ℂ (fun z => f (a,z)) (closedBall 0 2) := by
  refine h.analytic.comp (show DifferentiableOn ℂ (fun z : ℂ => ((a:ℂ),z)) (closedBall 0 2)
    by fun_prop) ?_
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  exact in_disk (real_inside ha) hz

private lemma row (h : DoubleDisk f M) (hM : 0 ≤ M) (hn : 0 < n) (hb : |b| ≤ 0.995) :
    (∫ t in (-1:ℝ)..1, ‖f (t,b)‖) ≤
    ((2*n+1)*100) * ((∫ p, arcNorm f p ∂arcMeasure.prod arcMeasure) + 2*M*(1/100)^(2*n)) := by
  have hf := h.integrable.1
  have hi := hf.integral_prod_left
  have hb' := Centre.interval_finite (by norm_num) (h.left hb)
  let B : ℝ := (2*n+1)*100
  let R : ℝ := M*(1/100)^(2*n)
  let G : ℝ → ℝ := fun x => ∫ y, arcNorm f (x,y) ∂arcMeasure
  have hg : Integrable G arcMeasure := hi
  have hc : Integrable (fun _ : ℝ => R) arcMeasure := integrable_const _
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have hx := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp hb'
  apply (integral_mono_ae hx ((hg.add hc).const_mul B) ?_).trans_eq
  · have hm : arcMeasure.real univ = 2 := by norm_num [arcMeasure,Measure.real,Real.volume_Ioc]
    simp only [Pi.add_apply,integral_const_mul,integral_add hg hc,integral_const,
      smul_eq_mul,hm,integral_prod _ hf]
    unfold G R B
    ring
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(-1:ℝ)) (b:=1))] with t ht
  have ht' := Ioc_subset_Icc_self ht
  have he := Centre.real_slice hb (h.right ht') hM
    (fun z hz => h.bound _ _ (real_inside ht') hz) hn
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)] at he
  exact he

theorem uniform (h : DoubleDisk f M) (hM : 0 ≤ M) (hn : 0 < n)
    (hA : 0 < A) (he : arcEnergy f ≤ 4*A^2) (ha : |a| ≤ 0.995) (hb : |b| ≤ 0.995) :
    ‖f (a,b)‖ ≤ ((2*n+1)*100)^2 * (4*A + 3*M*(1/100)^(2*n)) := by
  have hb' : ‖(b:ℂ)‖ ≤ 2 := real_inside (abs_le.mp (hb.trans (by norm_num)))
  have ht := Centre.real_slice ha (h.left hb) hM (fun z hz => h.bound _ _ hz hb') hn
  let B : ℝ := (2*n+1)*100
  have hp : 1 ≤ B := by unfold B; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hs := (h.row hM hn hb).trans (mul_le_mul_of_nonneg_left (add_le_add (h.l1 hA he)
    le_rfl) (zero_le_one.trans hp))
  apply ht.trans
  have hx := mul_le_mul_of_nonneg_left hs (zero_le_one.trans hp)
  have hr := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ B*M*(1/100)^(2*n) by have := zero_le_one.trans hp; positivity)
  unfold B at hx hr
  linarith only [hx,hr]

end DoubleDisk

end Kpz.Profile.UniformColour.Certificate.Square
