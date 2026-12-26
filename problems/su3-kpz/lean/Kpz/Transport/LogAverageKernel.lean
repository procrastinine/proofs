import Kpz.Transport.MomentsExponent
import Kpz.Transport.MomentsSpatial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Filter Set Real MeasureTheory Matrix
open scoped Topology ENNReal
namespace Kpz.Transport
open Kpz.LaxChain (LChain LConsts)
variable {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def chainDeparture (X : LChain c H) (k t : ℝ) := 1-LaxChain.Ckt X k t

theorem measurable_departure (X : LChain c H) : Measurable (Function.uncurry (chainDeparture X)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro t
    exact continuous_const.sub (LaxChain.continuous_Ckt X t)
  · intro k
    haveI := X.S_prob k
    change Measurable fun t => 1-LaxChain.Ckt X k t
    simp_rw [LaxChain.one_sub_Ckt_eq]
    have hm : StronglyMeasurable (fun v : ℝ × ℝ => 1-cos (v.2*v.1)) := (by fun_prop : Continuous _).stronglyMeasurable
    exact hm.integral_prod_right'.measurable

/-- The time integral of the change of a cosine transform is an absolute moment. -/
lemma absolute_moment_formula (S : Measure ℝ) [IsFiniteMeasure S] {r : ℝ} (hr : 0 < r) (hr' : r < 2)
    (hi : Integrable (fun ω : ℝ => |ω|^r) S) :
    IntegrableOn (fun t => (∫ ω, (1 - cos (ω*t)) ∂S)*weight r t) (Ioi 0) ∧
      (∫ t in Ioi 0, (∫ ω, (1 - cos (ω*t)) ∂S)*weight r t) =
        momentNormalizer r*freqMoment S r := by
  let f := fun (ω t : ℝ) => (1-cos (t*ω))*weight r t
  let σ := volume.restrict (Ioi (0:ℝ))
  have hf (ω t : ℝ) : 0 ≤ f ω t :=
    mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (weight_nonneg _ _)
  have he (ω : ℝ) : Integrable (f ω) σ ∧ (∫ t, f ω t ∂σ) = |ω|^r*momentNormalizer r :=
    fractionalKernel_dilate hr hr' ω
  have hints : Integrable (Function.uncurry f) (S.prod σ) := by
    apply (integrable_prod_iff (by dsimp [f,Function.uncurry,weight]; fun_prop)).mpr
    refine ⟨ae_of_all _ (fun ω => (he ω).1),(hi.mul_const (momentNormalizer r)).congr ?_⟩
    exact ae_of_all _ (fun ω => by
      simp only [Function.uncurry,Real.norm_of_nonneg (hf _ _)]; exact (he ω).2.symm)
  have hswap := integral_integral_swap hints
  have hf' (t : ℝ) : (∫ ω, f ω t ∂S) = (∫ ω, (1 - cos (ω*t)) ∂S)*weight r t := by
    dsimp only [f]
    rw [integral_mul_const]
    simp_rw [mul_comm t]
  refine ⟨hints.integral_prod_right.congr (ae_of_all _ hf'),?_⟩
  change (∫ t, (∫ ω, (1 - cos (ω*t)) ∂S)*weight r t ∂σ) = _
  simp_rw [← hf']
  rw [← hswap]
  simp_rw [(he _).2]
  rw [integral_mul_const,mul_comm]
  rfl

theorem departure_time_moment (X : LChain c H) {r : ℝ} (hr : 0 < r) (hr' : r < 2) (k : ℝ) :
    IntegrableOn (fun t => chainDeparture X k t * weight r t) (Ioi 0) ∧
      (∫ t in Ioi 0, chainDeparture X k t * weight r t) = momentNormalizer r * freqMoment (X.S k) r := by
  haveI := X.S_prob k
  have h := absolute_moment_formula (X.S k) hr hr' (integrable_freqMoment_le_two hr.le hr'.le
    (LaxChain.integrable_sq_of_ward (X.I_univ k) (X.ward k)))
  simp only [← LaxChain.one_sub_Ckt_eq] at h
  exact h

/-- `1 - C(k,t) ≤ (ι/2) D_k² t²`. -/
theorem departure_quadratic (X : LChain c H) (k t : ℝ) :
    chainDeparture X k t ≤ c.ι/2*(Dk k)^2*t^2 := by
  haveI := X.S_prob k
  have hi := LaxChain.integrable_sq_of_ward (X.I_univ k) (X.ward k)
  have he := Kpz.setIntegral_sq_of_ward (X.ward k) univ MeasurableSet.univ
  rw [Measure.restrict_univ,X.I_univ,ENNReal.toReal_ofReal c.ι_pos.le] at he
  rw [chainDeparture,LaxChain.one_sub_Ckt_eq]
  have hj : Integrable (fun ω => 1-cos (ω*t)) (X.S k) := by
    apply (integrable_const (2:ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sub_nonneg.mpr (cos_le_one _))]; linarith [neg_one_le_cos (ω*t)]
  calc _ ≤ ∫ ω : ℝ, ω^2*(t^2/2) ∂X.S k := integral_mono hj (hi.mul_const _) (fun ω => by nlinarith [one_sub_sq_div_two_le_cos (x := ω*t)])
    _ = _ := by rw [integral_mul_const,he]; ring

theorem time_window_error (c : LConsts) : ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r → r < 4/3 →
    ∃ U : ℝ, 0 < U ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k s t : ℝ), 1 ≤ s → s ≤ t →
      momentNormalizer r * freqMoment (X.S k) r -
          U*(Dk k)^2*exp ((4/3-r)*s+B*Phi s) - (2/r)*exp (-r*t)
        ≤ ∫ u in Ioc (exp s) (exp t), chainDeparture X k u * weight r u := by
  obtain ⟨C,hC,H⟩ := LaxChain.departure_upper c
  refine ⟨C,hC,fun r hr hr' => ?_⟩
  let K := C+c.ι/2*exp 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos hC (mul_pos (half_pos c.ι_pos) (exp_pos _))
  let a := 4/3-r
  have ha : 0 < a := sub_pos.mpr hr'
  refine ⟨K/a,div_pos hK ha,?_⟩
  intro H' _ _ _ X k s t hs hst
  have hΦ := mul_nonneg hC (Phi_nonneg s)
  have hi := departure_time_moment X hr (show r < 2 by linarith) k
  have lower (u : ℝ) (hU : u ∈ Ioc 0 (exp s)) :
      chainDeparture X k u ≤ K*(Dk k)^2*u^(4/3:ℝ)*exp (C*Phi s) := by
    have hp := hU.1
    have hlog := log_le_log hp hU.2
    rw [log_exp] at hlog
    have hpow : u^(4/3:ℝ) = exp ((4/3)*log u) := by rw [Real.rpow_def_of_pos hp]; congr 1; ring
    rw [hpow]
    by_cases h : 1 ≤ log u
    · have hh := H H' X k (log u) h
      rw [exp_log hp,←LaxChain.one_sub_Ckt_eq] at hh
      refine hh.trans ?_
      rw [exp_add]
      have hc : C ≤ K := by dsimp [K]; linarith [mul_pos (half_pos c.ι_pos) (exp_pos (1:ℝ))]
      have hu := Phi_mono (by linarith) hlog
      rw [← mul_assoc]
      gcongr
    · apply (departure_quadratic X k u).trans
      have hu : u^2 ≤ exp 1*exp ((4/3)*log u) := by
        conv_lhs => rw [← exp_log hp,sq,←exp_add]
        rw [←exp_add,exp_le_exp]; linarith
      have hk' : c.ι/2*exp 1 ≤ K := by dsimp [K]; linarith
      have hh := mul_le_mul_of_nonneg_left hu (mul_nonneg (half_pos c.ι_pos).le (sq_nonneg (Dk k)))
      have he := le_mul_of_one_le_right (show 0 ≤ K*(Dk k)^2*exp ((4/3)*log u) by positivity) (one_le_exp hΦ)
      refine hh.trans (le_trans ?_ he)
      have := mul_le_mul_of_nonneg_right hk' (mul_nonneg (sq_nonneg (Dk k)) (exp_pos ((4/3)*log u)).le)
      linarith
  have hI : IntegrableOn (fun u : ℝ => u^(a-1)) (Ioc 0 (exp s)) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := exp s) (by linarith : -1 < a-1)).1
  have hval : (∫ u in Ioc 0 (exp s), u^(a-1)) = exp (a*s)/a := by
    rw [← intervalIntegral.integral_of_le (exp_pos s).le,integral_rpow (Or.inl (by linarith)),sub_add_cancel,
      Real.zero_rpow ha.ne',sub_zero,← exp_mul]; congr 2; ring
  have hLow : (∫ u in Ioc 0 (exp s), chainDeparture X k u * weight r u) ≤ (K/a)*(Dk k)^2*exp (a*s+C*Phi s) := by
    calc _ ≤ ∫ u in Ioc 0 (exp s), (K*(Dk k)^2*exp (C*Phi s))*u^(a-1) := by
            apply setIntegral_mono_on (hi.1.mono_set (show Ioc 0 (exp s) ⊆ Ioi 0 from fun _ h => h.1)) (hI.const_mul _) measurableSet_Ioc
            intro u hu
            have hh := mul_le_mul_of_nonneg_right (lower u hu) (weight_nonneg r u)
            refine hh.trans_eq ?_
            have he : u^(4/3:ℝ)*weight r u = u^(a-1) := by rw [weight,abs_of_pos hu.1,← Real.rpow_add hu.1]; congr 1; dsimp [a]; ring
            rw [← he]; ring
      _ = _ := by rw [integral_const_mul,hval,exp_add]; ring
  have hLate : (∫ u in Ioi (exp t), chainDeparture X k u * weight r u) ≤ (2/r)*exp (-r*t) := by
    calc _ ≤ ∫ u in Ioi (exp t), 2 * u^(-1-r) := by
            apply setIntegral_mono_on (hi.1.mono_set (Ioi_subset_Ioi (exp_pos t).le))
              ((integrableOn_Ioi_rpow_of_lt (by linarith : -1-r < -1) (exp_pos t)).const_mul 2) measurableSet_Ioi
            intro u hu
            have := mul_le_mul_of_nonneg_right (LaxChain.one_sub_Ckt_le_two X k u) (weight_nonneg r u)
            simpa [chainDeparture,weight,abs_of_pos ((exp_pos t).trans (mem_Ioi.mp hu))] using this
      _ = _ := by rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) (exp_pos t),show -1-r+1 = -r by ring,← exp_mul]; ring_nf
  have hsub : Ioi (exp s) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (exp_pos s).le
  have h₁ := setIntegral_union (Ioc_disjoint_Ioi (le_rfl (a := exp s))) measurableSet_Ioi
    (hi.1.mono_set (show Ioc 0 (exp s) ⊆ Ioi 0 from fun _ h => h.1)) (hi.1.mono_set hsub)
  have h₂ := setIntegral_union (Ioc_disjoint_Ioi (le_rfl (a := exp t))) measurableSet_Ioi
    (hi.1.mono_set (show Ioc (exp s) (exp t) ⊆ Ioi 0 from fun _ h => (exp_pos s).trans h.1)) (hi.1.mono_set (Ioi_subset_Ioi (exp_pos t).le))
  rw [Ioc_union_Ioi_eq_Ioi (exp_pos s).le,hi.2] at h₁
  rw [Ioc_union_Ioi_eq_Ioi (exp_le_exp.mpr hst)] at h₂
  change _ - (K/a)*(Dk k)^2*exp (a*s+C*Phi s) - _ ≤ _
  linarith

end Kpz.Transport
