import Kpz.ThermalHierarchy.ZeroAtom

/-!
# Overlaps through a conserved multiplier, split by time scale

Let `U` be a unitary group and `M` a bounded operator that commutes with it.
An overlap `⟪q, M w⟫` is estimated by averages of the orbit of `w` over the
times `2^j`. The part removed at each scale moves onto the change of `q` in a
time of that scale. If the change of `q` and the integrated orbit of `w` are
both diffusive, each scale costs the same amount, so a larger overlap has to
come from the longest time.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace Kpz.ThermalHierarchy.Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

/-- The integral of the orbit of a vector up to the time `t`. -/
def orbit (U : ℝ → H →L[ℂ] H) (t : ℝ) (w : H) : H := ∫ s in (0:ℝ)..t, U s w

variable (hU : Inputs.UGroup U)
include hU

lemma norm_map (t : ℝ) (w : H) : ‖U t w‖ = ‖w‖ := by
  have h : ⟪U t w,U t w⟫_ℂ = ⟪w,w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hU.adj,← mul_apply_eq_comp,← hU.add,
      neg_add_cancel,hU.zero,one_apply_eq_self]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have h₁ : ‖U t w‖^2 = ‖w‖^2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h₁

lemma orbit_integrable (w : H) (a b : ℝ) :
    IntervalIntegrable (fun s => U s w) volume a b := (hU.cont w).intervalIntegrable _ _

lemma norm_orbit {t : ℝ} (ht : 0 ≤ t) (w : H) : ‖orbit U t w‖ ≤ t*‖w‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s => U s w) (C := ‖w‖) (fun s _ => (norm_map hU s w).le)
  rw [sub_zero,abs_of_nonneg ht,mul_comm] at h
  exact h

/-- The mean of the orbit up to the time `t`, as an operator. -/
def mean (t : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous {
    toFun := fun w => (t:ℂ)⁻¹ • orbit U t w
    map_add' := fun v w => by
      unfold orbit
      simp only [map_add]
      rw [intervalIntegral.integral_add (orbit_integrable hU v _ _) (orbit_integrable hU w _ _),
        smul_add]
    map_smul' := fun c w => by
      unfold orbit
      simp only [map_smul,RingHom.id_apply]
      rw [intervalIntegral.integral_smul,smul_comm] } 1 (fun w => by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [orbit]
    change ‖(t:ℂ)⁻¹ • orbit U t w‖ ≤ _
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => U s w) (C := ‖w‖) (fun s _ => (norm_map hU s w).le)
    rw [sub_zero] at h
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,one_mul,
      inv_mul_le_iff₀ (abs_pos.mpr ht),mul_comm]
    exact h)

lemma mean_apply (t : ℝ) (w : H) : mean hU t w = (t:ℂ)⁻¹ • orbit U t w := rfl

lemma mean_norm (t : ℝ) : ‖mean hU t‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma mean_comm {T : H →L[ℂ] H} (hT : ∀ s, T * U s = U s * T) (t : ℝ) :
    T * mean hU t = mean hU t * T := by
  ext w
  rw [mul_apply_eq_comp,mul_apply_eq_comp,mean_apply,mean_apply,map_smul]
  congr 1
  unfold orbit
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (orbit_integrable hU w _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact congrArg (fun A : H →L[ℂ] H => A w) (hT s)

lemma group_comm (s t : ℝ) : U t * U s = U s * U t := by
  rw [← hU.add,← hU.add,add_comm]

lemma mean_group (t s : ℝ) : mean hU t * U s = U s * mean hU t :=
  (mean_comm hU (fun r => group_comm hU r s) t).symm

/-- The part of a vector removed by the mean over a time is orthogonal to vectors that hardly
change during that time. -/
lemma removed_overlap {q x : H} {t E : ℝ} (ht : 0 < t)
    (hq : ∀ u ∈ Icc 0 t, ‖U u q - q‖ ≤ E) :
    ‖⟪q,x - mean hU t x⟫_ℂ‖ ≤ E*‖x‖ := by
  have htc : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h₁ : x - mean hU t x = (t:ℂ)⁻¹ • ∫ s in (0:ℝ)..t, (x - U s x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (orbit_integrable hU x _ _),
      intervalIntegral.integral_const,sub_zero,smul_sub,mean_apply]
    congr 1
    rw [← Complex.coe_smul,smul_smul,inv_mul_cancel₀ htc,one_smul]
  have h₂ : ⟪q,x - mean hU t x⟫_ℂ = (t:ℂ)⁻¹*∫ s in (0:ℝ)..t, ⟪q,x - U s x⟫_ℂ := by
    rw [h₁,inner_smul_right]
    congr 1
    exact ((innerSL ℂ q).intervalIntegral_comp_comm
      (intervalIntegrable_const.sub (orbit_integrable hU x _ _))).symm
  have h₃ : ∀ s ∈ uIoc 0 t, ‖⟪q,x - U s x⟫_ℂ‖ ≤ E*‖x‖ := fun s hs => by
    rw [uIoc_of_le ht.le] at hs
    have h₄ : ⟪q,x - U s x⟫_ℂ = ⟪q - U (-s) q,x⟫_ℂ := by
      rw [inner_sub_right,inner_sub_left,← hU.adj,ContinuousLinearMap.adjoint_inner_left]
    have h₅ : ‖q - U (-s) q‖ = ‖U s q - q‖ := by
      rw [← norm_map hU s (q - U (-s) q),map_sub,← mul_apply_eq_comp,← hU.add,add_neg_cancel,
        hU.zero,one_apply_eq_self]
    rw [h₄]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h₅]
    exact mul_le_mul_of_nonneg_right (hq s ⟨hs.1.le,hs.2⟩) (norm_nonneg _)
  have h₄ := intervalIntegral.norm_integral_le_of_norm_le_const h₃
  rw [sub_zero,abs_of_pos ht] at h₄
  rw [h₂,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ht.le,
    inv_mul_le_iff₀ ht,mul_comm t]
  exact h₄

/-- The successive means over the times `1, 2, …, 2^(j-1)`. -/
def smooth : ℕ → H →L[ℂ] H
  | 0 => 1
  | j+1 => mean hU (2^j) * smooth j

lemma smooth_group (j : ℕ) (s : ℝ) : smooth hU j * U s = U s * smooth hU j := by
  induction j with
  | zero => rw [smooth,one_mul,mul_one]
  | succ j ih => rw [smooth,mul_assoc,ih,← mul_assoc,mean_group,mul_assoc]

lemma smooth_norm (j : ℕ) : ‖smooth hU j‖ ≤ 1 := by
  induction j with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    exact (norm_mul_le _ _).trans (mul_le_one₀ (mean_norm hU _) (norm_nonneg _) ih)

lemma smooth_succ (j : ℕ) (w : H) : ‖smooth hU (j+1) w‖ ≤ ‖orbit U (2^j) w‖/2^j := by
  rw [smooth,← mean_comm hU (smooth_group hU j),mul_apply_eq_comp]
  refine ((smooth hU j).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (smooth_norm hU j)
    (norm_nonneg _)).trans (le_of_eq ?_))
  rw [one_mul,mean_apply,norm_smul,norm_inv,← div_eq_inv_mul]
  push_cast
  rw [norm_pow,Complex.norm_ofNat]

/-- **The overlap through a conserved multiplier.** The constant `b` bounds the change of `q` and
`b'` the integrated orbit of `w`, both relative to the time. -/
theorem overlap_bound {M : H →L[ℂ] H} (hM : ∀ t, M * U t = U t * M) {Λ : ℝ} (hΛ : ‖M‖ ≤ Λ)
    {q w : H} {b b' : ℝ} (hb : 0 ≤ b) {N : ℕ}
    (hq : ∀ u ∈ Icc (0:ℝ) (2^N), ‖U u q - q‖^2 ≤ b*(1+u))
    (hw : ∀ u ∈ Icc (1:ℝ) (2^N), ‖orbit U u w‖^2 ≤ b'*u) (hw₀ : ‖w‖^2 ≤ b') :
    ‖⟪q,M w⟫_ℂ‖ ≤ Λ*((N+1)*(2*Real.sqrt (b*b')) + ‖q‖*(‖orbit U (2^N) w‖/2^N)) := by
  have hΛ₀ : 0 ≤ Λ := (norm_nonneg _).trans hΛ
  have hb' : 0 ≤ b' := (sq_nonneg _).trans hw₀
  have hstep (j : ℕ) (hj : j ≤ N) :
      ‖⟪q,M (smooth hU j w) - M (smooth hU (j+1) w)⟫_ℂ‖ ≤ Λ*(2*Real.sqrt (b*b')) := by
    have h₁ : M (smooth hU (j+1) w) = mean hU (2^j) (M (smooth hU j w)) := by
      rw [smooth,mul_apply_eq_comp]
      exact congrArg (fun A : H →L[ℂ] H => A (smooth hU j w)) (mean_comm hU hM _)
    have hp : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hpN : (2:ℝ)^j ≤ 2^N := pow_le_pow_right₀ (by norm_num) hj
    rw [h₁]
    refine (removed_overlap hU (E := Real.sqrt (b*(1+2^j))) (by positivity) (fun u hu => ?_)).trans ?_
    · refine Real.le_sqrt_of_sq_le ((hq u ⟨hu.1,hu.2.trans hpN⟩).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hb
    have h₂ : ‖smooth hU j w‖^2*2^j ≤ 2*b' := by
      cases j with
      | zero =>
        rw [smooth,one_apply_eq_self,pow_zero,mul_one]
        linarith
      | succ i =>
        have h₃ := hw (2^i) ⟨one_le_pow₀ (by norm_num),
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)).trans hpN⟩
        have h₄ := pow_le_pow_left₀ (norm_nonneg _) (smooth_succ hU i w) 2
        have h₅ : (0:ℝ) < 2^i := by positivity
        rw [div_pow] at h₄
        have h₆ : ‖smooth hU (i+1) w‖^2 ≤ b'/2^i := by
          refine h₄.trans ?_
          rw [div_le_div_iff₀ (by positivity) h₅]
          calc _ ≤ b'*2^i*2^i := mul_le_mul_of_nonneg_right h₃ h₅.le
            _ = _ := by ring
        calc _ ≤ b'/2^i*2^(i+1) := mul_le_mul_of_nonneg_right h₆ (by positivity)
          _ = _ := by rw [pow_succ]; field_simp
    have h₃ : ‖M (smooth hU j w)‖ ≤ Λ*‖smooth hU j w‖ :=
      (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))
    calc _ ≤ Real.sqrt (b*(1+2^j))*(Λ*‖smooth hU j w‖) :=
          mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg _)
      _ = Λ*(Real.sqrt (b*(1+2^j))*‖smooth hU j w‖) := by ring
      _ ≤ Λ*(2*Real.sqrt (b*b')) := by
        refine mul_le_mul_of_nonneg_left ?_ hΛ₀
        rw [show 2*Real.sqrt (b*b') = Real.sqrt (4*(b*b')) by
          rw [Real.sqrt_mul (show (0:ℝ) ≤ 4 by norm_num) (b*b'),
            show Real.sqrt 4 = 2 by
              rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]]
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        have h₅ : b*(1+2^j)*‖smooth hU j w‖^2 ≤ b*(2*2^j)*‖smooth hU j w‖^2 := by
          gcongr; linarith
        have h₆ : b*(2*2^j)*‖smooth hU j w‖^2 = 2*b*(‖smooth hU j w‖^2*2^j) := by ring
        rw [h₆] at h₅
        refine h₅.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq ?_))
        ring
  have hsum : ⟪q,M w⟫_ℂ = (∑ j ∈ Finset.range (N+1),
      ⟪q,M (smooth hU j w) - M (smooth hU (j+1) w)⟫_ℂ) + ⟪q,M (smooth hU (N+1) w)⟫_ℂ := by
    simp only [inner_sub_right]
    rw [Finset.sum_range_sub' (fun j => ⟪q,M (smooth hU j w)⟫_ℂ),sub_add_cancel]
    rfl
  have hlast : ‖⟪q,M (smooth hU (N+1) w)⟫_ℂ‖ ≤ Λ*(‖q‖*(‖orbit U (2^N) w‖/2^N)) := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h₁ : ‖M (smooth hU (N+1) w)‖ ≤ Λ*(‖orbit U (2^N) w‖/2^N) :=
      (M.le_opNorm _).trans (mul_le_mul hΛ (smooth_succ hU N w) (norm_nonneg _) hΛ₀)
    calc _ ≤ ‖q‖*(Λ*(‖orbit U (2^N) w‖/2^N)) := mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
      _ = _ := by ring
  rw [hsum,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ hlast)
  refine (norm_sum_le_of_le _ fun j hj => hstep j (by
    have := Finset.mem_range.mp hj; omega)).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast; ring

/-- The same bound at an arbitrary final time `τ 2^N` with `1 ≤ τ ≤ 2`. -/
theorem overlap_bound_at {M : H →L[ℂ] H} (hM : ∀ t, M * U t = U t * M) {Λ : ℝ} (hΛ : ‖M‖ ≤ Λ)
    {q w : H} {b b' τ : ℝ} (hb : 0 ≤ b) (hτ : 1 ≤ τ) (hτ' : τ ≤ 2) {N : ℕ}
    (hq : ∀ u ∈ Icc (0:ℝ) (τ*2^N), ‖U u q - q‖^2 ≤ b*(1+u))
    (hw : ∀ u ∈ Icc (1:ℝ) (τ*2^N), ‖orbit U u w‖^2 ≤ b'*u) (hw₀ : ‖w‖^2 ≤ b') :
    ‖⟪q,M w⟫_ℂ‖ ≤ Λ*((N+1)*(2*Real.sqrt (2*b*b')) +
      ‖q‖*(‖orbit U (τ*2^N) w‖/(τ*2^N))) := by
  have hτ₀ : 0 < τ := by linarith
  have hb' : 0 ≤ b' := (sq_nonneg _).trans hw₀
  have hV : Inputs.UGroup (fun s => U (τ*s)) :=
    ⟨by simp only [mul_zero,hU.zero],fun s t => by simp only [mul_add,hU.add],
      fun t => by simp only [hU.adj,mul_neg],fun v => (hU.cont v).comp (continuous_const.mul
        continuous_id)⟩
  have ho (u : ℝ) : orbit (fun s => U (τ*s)) u w = τ⁻¹ • orbit U (τ*u) w := by
    unfold orbit
    rw [intervalIntegral.integral_comp_mul_left (fun s => U s w) hτ₀.ne',mul_zero]
  have hn (u : ℝ) : ‖orbit (fun s => U (τ*s)) u w‖ = ‖orbit U (τ*u) w‖/τ := by
    rw [ho,norm_smul,norm_inv,Real.norm_of_nonneg hτ₀.le,← div_eq_inv_mul]
  have h := overlap_bound hV (M := M) (fun t => hM (τ*t)) hΛ (q := q) (w := w) (b := 2*b) (b' := b')
    (by positivity) (N := N) (fun u hu => ?_) (fun u hu => ?_) hw₀
  · rw [hn] at h
    refine h.trans (le_of_eq ?_)
    rw [div_div]
  · refine (hq (τ*u) ⟨mul_nonneg hτ₀.le hu.1,mul_le_mul_of_nonneg_left hu.2 hτ₀.le⟩).trans ?_
    have := mul_le_mul_of_nonneg_right hτ' hu.1
    nlinarith [hu.1]
  · rw [hn,div_pow,div_le_iff₀ (by positivity)]
    have h₁ := hw (τ*u) ⟨by nlinarith [hu.1],mul_le_mul_of_nonneg_left hu.2 hτ₀.le⟩
    refine h₁.trans ?_
    have h₃ : 0 ≤ u := zero_le_one.trans hu.1
    have h₂ : τ*u ≤ u*τ^2 := by
      have := mul_nonneg h₃ (mul_nonneg hτ₀.le (sub_nonneg.mpr hτ))
      nlinarith
    calc _ ≤ b'*(u*τ^2) := mul_le_mul_of_nonneg_left h₂ hb'
      _ = _ := by ring

end Kpz.ThermalHierarchy.Scale
