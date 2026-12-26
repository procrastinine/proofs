import Kpz.ThermalPressure.FejerMean
import Kpz.ThermalPressure.ThermalPulse
import Kpz.Profile.SharpPhysical

/-!
# The Fejér sum of the limiting profile

The covariance of the profile decays faster than `(1+|x|)^{-9/8}` and is Hölder continuous. The sum
of its values on a lattice of small spacing, with the weights of a Fejér mean of large order and
with a cosine, is therefore close to its cosine transform (`lattice_sum`). For the covariance on a
dilated line the transform is the profile in the momentum (`scaled_transform`).
-/

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology

namespace Kpz.ThermalPressure.Fejer
open Kpz.Profile Kpz.ThermalPressure.Kernel Kpz.Rows

variable {g : ℝ → ℝ}

/-- The part of the weight of a Fejér mean beyond the constant one. -/
lemma tent_defect {Λ u : ℝ} (hΛ : 0 < Λ) (hu : 0 ≤ u) :
    0 ≤ 1 - max (1-u/Λ) 0 ∧ 1 - max (1-u/Λ) 0 ≤ Λ^(-(1/16):ℝ)*(1+|u|)^(1/16:ℝ) := by
  have h₀ : 0 ≤ u/Λ := by positivity
  refine ⟨sub_nonneg.mpr (max_le (by linarith) zero_le_one),?_⟩
  have h₁ : Λ^(-(1/16):ℝ)*(1+|u|)^(1/16:ℝ) = ((1+|u|)/Λ)^(1/16:ℝ) := by
    rw [Real.div_rpow (by positivity) hΛ.le,Real.rpow_neg hΛ.le]; ring
  have h₂ : (u/Λ)^(1/16:ℝ) ≤ ((1+|u|)/Λ)^(1/16:ℝ) := by
    refine Real.rpow_le_rpow h₀ (div_le_div_of_nonneg_right ?_ hΛ.le) (by norm_num)
    linarith [le_abs_self u]
  rw [h₁]
  refine le_trans ?_ h₂
  rcases le_total (u/Λ) 1 with h | h
  · have h₃ := Real.rpow_le_rpow_of_exponent_ge' h₀ h (by norm_num) (by norm_num : (1/16:ℝ) ≤ 1)
    rw [Real.rpow_one] at h₃
    linarith [le_max_left (1-u/Λ) 0]
  · have h₃ := Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/16)
    linarith [le_max_right (1-u/Λ) 0]

/-- The change of the summand on one step of the lattice. -/
lemma step_change {B H h p Λ a u : ℝ} (hB : ∀ u, |g u| ≤ B) (hH₀ : 0 ≤ H)
    (hH : ∀ u v, |g u - g v| ≤ H*sqrt |u-v|) (hΛ : 0 < Λ) (hu : |a-u| ≤ h) (hu₀ : 0 ≤ u)
    (huΛ : u ≤ Λ) :
    |(1-a/Λ)*(cos (p*a)*g a) - (1-u/Λ)*(cos (p*u)*g u)| ≤ H*sqrt h + |p| *h*B + h*B/Λ := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h₁ : |cos (p*a)*g a - cos (p*u)*g u| ≤ H*sqrt h + |p| *h*B := by
    have e : cos (p*a)*g a - cos (p*u)*g u =
        cos (p*a)*(g a - g u) + (cos (p*a) - cos (p*u))*g u := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ((hH a u).trans ?_)
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) hH₀
    · rw [abs_mul]
      have h₂ := abs_cos_sub_cos_le (p*a) (p*u)
      rw [← mul_sub,abs_mul] at h₂
      exact mul_le_mul (h₂.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _))) (hB u)
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hu))
  have e : (1-a/Λ)*(cos (p*a)*g a) - (1-u/Λ)*(cos (p*u)*g u) =
      (1-u/Λ)*(cos (p*a)*g a - cos (p*u)*g u) + (u-a)/Λ*(cos (p*a)*g a) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h₂ : 0 ≤ u/Λ := by positivity
    have h₃ : u/Λ ≤ 1 := (div_le_one hΛ).mpr huΛ
    rw [abs_mul,abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h₁
  · rw [abs_mul,abs_mul,abs_div,abs_of_pos hΛ,abs_sub_comm]
    have h₂ : |cos (p*a)| * |g a| ≤ B :=
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (hB a)
    calc _ ≤ h/Λ*B := mul_le_mul (div_le_div_of_nonneg_right hu hΛ.le) h₂ (by positivity)
          (div_nonneg ((abs_nonneg _).trans hu) hΛ.le)
      _ = _ := by ring

/-- **The Fejér sum on a lattice of spacing `h`** for an even function with a Hölder bound and an
integrable tail. The number `Λ = L h` is the length of the lattice. -/
theorem lattice_sum (hc : Continuous g) (he : Function.Even g) {B H M : ℝ} (hB : ∀ u, |g u| ≤ B)
    (hH₀ : 0 ≤ H) (hH : ∀ u v, |g u - g v| ≤ H*sqrt |u-v|) (hi : Integrable g)
    (hw : Integrable fun u => (1+|u|)^(1/16:ℝ)*|g u|) (hM : ∫ u, (1+|u|)^(1/16:ℝ)*|g u| ≤ M)
    {L : ℕ} (hL : 0 < L) {h : ℝ} (hh : 0 < h) (p : ℝ) :
    |h*∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*g (j*h)) - ∫ u, cos (p*u)*g u| ≤
      h*B + 2*(L*h)*(H*sqrt h + |p| *h*B + h*B/(L*h)) + 2*((L*h)^(-(1/16):ℝ)*M) := by
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  obtain ⟨Λ,hΛ⟩ : ∃ Λ : ℝ, Λ = L*h := ⟨_,rfl⟩
  have hΛ₀ : 0 < Λ := by rw [hΛ]; positivity
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨f,hf⟩ : ∃ f : ℝ → ℝ, f = fun u => cos (p*u)*g u := ⟨_,rfl⟩
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hfe : Function.Even f := by
    intro u; rw [hf]; simp only [mul_neg,cos_neg,he u]
  have hfi : Integrable f := by
    rw [hf]
    exact hi.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun p => abs_cos_le_one _)
  have hfb (u) : |f u| ≤ |g u| := by
    rw [hf,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  obtain ⟨W,hW⟩ : ∃ W : ℝ → ℝ, W = fun u => max (1-u/Λ) 0 := ⟨_,rfl⟩
  have hWc : Continuous W := by rw [hW]; fun_prop
  have hWf : Continuous fun u => W u*f u := hWc.mul hfc
  -- the sum as twice a sum over the half line
  have hsum : h*∑ j ∈ Finset.range L, weight L j*f (j*h) =
      2*(∑ j ∈ Finset.range L, h*(W (j*h)*f (j*h))) - h*f 0 := by
    have hterm (j : ℕ) (hj : j ∈ Finset.range L) : weight L j*f (j*h) =
        2*(W (j*h)*f (j*h)) - (if j = 0 then f 0 else 0) := by
      have hj' : (j:ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.mp hj).le
      have h₁ : W (j*h) = 1-(j:ℝ)/L := by
        rw [hW,hΛ]
        simp only
        rw [mul_div_mul_right _ _ hh.ne',max_eq_left (sub_nonneg.mpr ((div_le_one hL₀).mpr hj'))]
      rw [h₁]
      unfold weight
      by_cases hj₀ : j = 0
      · subst hj₀; simp; ring
      · simp only [hj₀,ite_false]; ring
    rw [Finset.sum_congr rfl hterm,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_ite_eq' (Finset.range L) 0 (fun _ => f 0),← Finset.mul_sum]
    simp only [Finset.mem_range,hL,ite_true]
    ring
  -- the sum and the integral over the interval
  have hriemann : |(∑ j ∈ Finset.range L, h*(W (j*h)*f (j*h))) - ∫ u in (0:ℝ)..Λ, W u*f u| ≤
      Λ*(H*sqrt h + |p| *h*B + h*B/Λ) := by
    have h₁ := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun u => W u*f u) (a := fun j : ℕ => (j:ℝ)*h) (n := L)
      (fun j _ => hWf.intervalIntegrable _ _)
    simp only [Nat.cast_zero,zero_mul] at h₁
    rw [hΛ,← h₁,← Finset.sum_sub_distrib,← hΛ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h₂ (j : ℕ) (hj : j ∈ Finset.range L) :
        |h*(W (j*h)*f (j*h)) - ∫ u in ((j:ℝ)*h)..(((j+1:ℕ):ℝ)*h), W u*f u| ≤
          (H*sqrt h + |p| *h*B + h*B/Λ)*h := by
      have hj' : (j:ℝ)+1 ≤ L := by exact_mod_cast Finset.mem_range.mp hj
      have hle : (j:ℝ)*h ≤ ((j+1:ℕ):ℝ)*h := by push_cast; nlinarith
      have h₃ : h*(W (j*h)*f (j*h)) = ∫ _ in ((j:ℝ)*h)..(((j+1:ℕ):ℝ)*h), W (j*h)*f (j*h) := by
        rw [intervalIntegral.integral_const,smul_eq_mul]; push_cast; ring
      rw [h₃,← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hWf.intervalIntegrable _ _),← norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := H*sqrt h + |p| *h*B + h*B/Λ) fun u hu => ?_).trans (le_of_eq ?_)
      · rw [uIoc_of_le hle] at hu
        push_cast at hu
        have hu₀ : 0 ≤ u := le_trans (by positivity) hu.1.le
        have huΛ : u ≤ Λ := by
          rw [hΛ]
          exact hu.2.trans (mul_le_mul_of_nonneg_right hj' hh.le)
        have ha : (j:ℝ)*h ≤ Λ := hu.1.le.trans huΛ
        have hWu (z : ℝ) (hz : z ≤ Λ) : W z = 1-z/Λ := by
          rw [hW]
          exact max_eq_left (sub_nonneg.mpr ((div_le_one hΛ₀).mpr hz))
        rw [hWu _ ha,hWu _ huΛ,hf,norm_eq_abs]
        refine step_change hB hH₀ hH hΛ₀ ?_ hu₀ huΛ
        rw [abs_sub_comm,abs_of_pos (by linarith [hu.1])]
        linarith [hu.2]
      · rw [show ((j+1:ℕ):ℝ)*h - (j:ℝ)*h = h by push_cast; ring,abs_of_pos hh]
    refine (Finset.sum_le_sum h₂).trans (le_of_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hΛ]
    ring
  -- the integral over the interval and over the half line
  have htail : |(∫ u in (0:ℝ)..Λ, W u*f u) - ∫ u in Ioi (0:ℝ), f u| ≤ Λ^(-(1/16):ℝ)*M := by
    have hW₁ (u : ℝ) (hu : 0 ≤ u) : 0 ≤ 1 - W u ∧ 1 - W u ≤ Λ^(-(1/16):ℝ)*(1+|u|)^(1/16:ℝ) := by
      rw [hW]; exact tent_defect hΛ₀ hu
    have h₁ : ∫ u in (0:ℝ)..Λ, W u*f u = ∫ u in Ioi (0:ℝ), W u*f u := by
      rw [intervalIntegral.integral_of_le hΛ₀.le]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun u (hu : u ∈ Ioc 0 Λ) => hu.1) fun u hu => ?_).symm
      have hu' : Λ < u := by
        by_contra h
        exact hu.2 ⟨hu.1,not_lt.mp h⟩
      rw [hW]
      simp only
      rw [max_eq_right (sub_nonpos.mpr ((one_le_div hΛ₀).mpr hu'.le)),zero_mul]
    have hWi : IntegrableOn (fun u => W u*f u) (Ioi 0) := by
      refine hfi.norm.integrableOn.mono' hWf.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have h₂ : 0 ≤ W u := by rw [hW]; exact le_max_right _ _
      rw [norm_of_nonneg h₂]
      linarith [(hW₁ u (mem_Ioi.mp hu).le).1]
    rw [h₁,← integral_sub hWi hfi.integrableOn,← norm_eq_abs]
    have hwi := hw.const_mul (Λ^(-(1/16):ℝ))
    refine (norm_integral_le_of_norm_le hwi.integrableOn ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      obtain ⟨h₂,h₃⟩ := hW₁ u (mem_Ioi.mp hu).le
      rw [show W u*f u - f u = -((1 - W u)*f u) by ring,norm_neg,norm_mul,norm_of_nonneg h₂,
        norm_eq_abs,← mul_assoc]
      exact mul_le_mul h₃ (hfb u) (abs_nonneg _) (by positivity)
    · refine (setIntegral_le_integral hwi (ae_of_all _ fun u => ?_)).trans ?_
      · change 0 ≤ Λ^(-(1/16):ℝ)*((1+|u|)^(1/16:ℝ)*|g u|)
        positivity
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hhalf : ∫ u, f u = 2*∫ u in Ioi (0:ℝ), f u := by
    rw [← integral_comp_abs]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    rcases abs_choice u with h | h
    · simp only [h]
    · simp only [h,hfe u]
  have hgoal : h*∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*g (j*h)) - ∫ u, cos (p*u)*g u =
      2*((∑ j ∈ Finset.range L, h*(W (j*h)*f (j*h))) - ∫ u in (0:ℝ)..Λ, W u*f u) +
        2*((∫ u in (0:ℝ)..Λ, W u*f u) - ∫ u in Ioi (0:ℝ), f u) - h*f 0 := by
    have h₁ : h*∑ j ∈ Finset.range L, weight L j*(cos (p*(j*h))*g (j*h)) =
        h*∑ j ∈ Finset.range L, weight L j*f (j*h) := by rw [hf]
    have h₂ : ∫ u, cos (p*u)*g u = ∫ u, f u := by rw [hf]
    rw [h₁,h₂,hsum,hhalf]
    ring
  rw [hgoal,← hΛ]
  have h₀ : |h*f 0| ≤ h*B := by
    rw [abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((hfb 0).trans (hB 0)) hh.le
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) h₀).trans ?_
  rw [abs_mul,abs_mul,abs_two]
  linarith

section Profile
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}

/-- The covariance of the profile decays with a power larger than one. -/
lemma gamma_power (hΓ : StrongLimit q Γ) (hd : 2 ≤ d) (hq : q.conjTranspose = q) (hq₀ : q ≠ 0)
    (hqt : Matrix.trace q = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |gamma Γ x| ≤ C*(1+|x|)^(-(9/8):ℝ) := by
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨-,G,-,hG,-,-,-,-,⟨C,hC,hb⟩,-⟩ := exchange_profile hd hq hq₀ hqt
  obtain rfl : Γ = G := hΓ.unique hG
  refine ⟨C*(2*88^11),by positivity,fun x => (hb x).trans ?_⟩
  obtain ⟨z,hz⟩ : ∃ z, z = 1+|x| := ⟨_,rfl⟩
  have hz₁ : 1 ≤ z := by rw [hz]; linarith [abs_nonneg x]
  have hz₀ : 0 < z := by linarith
  have h₁ : log (2+|x|) ≤ 88*(2*z)^(1/88:ℝ) := by
    refine (log_le_log (by positivity) (by rw [hz]; linarith [abs_nonneg x] :
      2+|x| ≤ 2*z)).trans ((log_le_rpow_div (by positivity) (by norm_num :
        (0:ℝ) < 1/88)).trans (le_of_eq (by ring)))
  have h₂ : log (2+|x|)^11 ≤ 2*88^11*z^(1/8:ℝ) := by
    have h₀ : 0 ≤ log (2+|x|) := log_nonneg (by linarith [abs_nonneg x])
    calc _ ≤ (88*(2*z)^(1/88:ℝ))^11 := pow_le_pow_left₀ h₀ h₁ 11
      _ = 88^11*(2*z)^(1/8:ℝ) := by
        rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]; norm_num
      _ = 88^11*(2^(1/8:ℝ)*z^(1/8:ℝ)) := by rw [Real.mul_rpow (by norm_num) hz₀.le]
      _ ≤ 88^11*(2*z^(1/8:ℝ)) := by
        have h₃ : (2:ℝ)^(1/8:ℝ) ≤ 2 := by
          calc _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = _ := Real.rpow_one 2
        gcongr
      _ = _ := by ring
  have h₃ : z^(-5/4:ℝ)*z^(1/8:ℝ) = z^(-(9/8):ℝ) := by rw [← Real.rpow_add hz₀]; norm_num
  rw [← hz]
  calc _ ≤ C*z^(-5/4:ℝ)*(2*88^11*z^(1/8:ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa only [hz] using h₂) (by positivity)
    _ = C*(2*88^11)*(z^(-5/4:ℝ)*z^(1/8:ℝ)) := by ring
    _ = _ := by rw [h₃]

/-- The covariance of the profile on a dilated line. -/
theorem scaled_covariance (hΓ : StrongLimit q Γ) (hd : 2 ≤ d) (hq : q.conjTranspose = q)
    (hq₀ : q ≠ 0) (hqt : Matrix.trace q = 0) {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    ∃ B H M : ℝ, 0 ≤ B ∧ 0 ≤ H ∧ 0 ≤ M ∧
      Continuous (fun u => scaledGamma Γ b (a*u)) ∧ Function.Even (fun u => scaledGamma Γ b (a*u)) ∧
      (∀ u, |scaledGamma Γ b (a*u)| ≤ B) ∧
      (∀ u v, |scaledGamma Γ b (a*u) - scaledGamma Γ b (a*v)| ≤ H*sqrt |u-v|) ∧
      Integrable (fun u => scaledGamma Γ b (a*u)) ∧
      Integrable (fun u => (1+|u|)^(1/16:ℝ)*|scaledGamma Γ b (a*u)|) ∧
      ∫ u, (1+|u|)^(1/16:ℝ)*|scaledGamma Γ b (a*u)| ≤ M ∧
      ∀ p, ∫ u, cos (p*u)*scaledGamma Γ b (a*u) =
        2*a*((|b|^(2/3:ℝ)/a)^2*Γ (|b|^(2/3:ℝ)/a*p)) := by
  obtain ⟨r,hr⟩ : ∃ r, r = |b|^(2/3:ℝ) := ⟨_,rfl⟩
  have hr₀ : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos (abs_pos.mpr hb) _
  obtain ⟨s,hs⟩ : ∃ s, s = a/r := ⟨_,rfl⟩
  have hs₀ : 0 < s := by rw [hs]; positivity
  have hΓi := hΓ.integrable hd hq hq₀ hqt
  have hΓe := hΓ.even hd hq hq₀ hqt
  have hgc := gamma_continuous hΓi hΓe
  obtain ⟨C,hC,hdecay⟩ := gamma_power hΓ hd hq hq₀ hqt
  obtain ⟨H,hH,hhol⟩ := gamma_holder hΓ hd hq hq₀ hqt
  obtain ⟨g,hg⟩ : ∃ g : ℝ → ℝ, g = fun u => scaledGamma Γ b (a*u) := ⟨_,rfl⟩
  have hg' (u : ℝ) : g u = r*gamma Γ (s*u) := by
    rw [hg,hr,hs,hr]
    unfold scaledGamma
    simp only
    congr 2
    ring
  have hgi : Integrable (gamma Γ) := by
    refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 9/8) (by norm_num)).const_mul
      C).mono' hgc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_eq_abs,norm_eq_abs]
    exact hdecay x
  have hcont : Continuous g := by
    rw [funext hg']; exact continuous_const.mul (hgc.comp (continuous_const.mul continuous_id))
  -- the bound with the weight, in the original variable
  obtain ⟨c,hc⟩ : ∃ c, c = (1+s⁻¹)^(9/8:ℝ) := ⟨_,rfl⟩
  have hc₀ : 0 < c := by rw [hc]; positivity
  have hpow (u : ℝ) : |g u| ≤ r*C*c*(1+|u|)^(-(9/8):ℝ) := by
    rw [hg',abs_mul,abs_of_pos hr₀]
    have h₁ : 1+|u| ≤ (1+s⁻¹)*(1+|s*u|) := by
      rw [abs_mul,abs_of_pos hs₀]
      have h₂ : 0 ≤ s⁻¹ := by positivity
      have h₃ : 0 ≤ s*|u| := by positivity
      have h₄ : s⁻¹*(s*|u|) = |u| := by field_simp
      nlinarith
    have h₂ : (1+|s*u|)^(-(9/8):ℝ) ≤ c*(1+|u|)^(-(9/8):ℝ) := by
      have h₃ := Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ) < 1+|u|) h₁
        (by norm_num : (-(9/8):ℝ) ≤ 0)
      rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ 1+s⁻¹),
        ← hc] at h₃
      have h₄ := mul_le_mul_of_nonneg_left h₃ hc₀.le
      rwa [← mul_assoc,mul_inv_cancel₀ hc₀.ne',one_mul] at h₄
    calc _ ≤ r*(C*(1+|s*u|)^(-(9/8):ℝ)) := mul_le_mul_of_nonneg_left (hdecay _) hr₀.le
      _ ≤ r*(C*(c*(1+|u|)^(-(9/8):ℝ))) := by gcongr
      _ = _ := by ring
  have hw : Integrable fun u => (1+|u|)^(1/16:ℝ)*|g u| := by
    refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 17/16)
      (by norm_num)).const_mul (r*C*c)).mono' ?_ (ae_of_all _ fun u => ?_)
    · exact ((((continuous_const (y := (1:ℝ))).add continuous_abs).rpow_const fun u =>
        Or.inl (add_pos_of_pos_of_nonneg one_pos (abs_nonneg u)).ne').mul
          hcont.abs).aestronglyMeasurable
    · have h₁ : 0 < 1+|u| := by positivity
      rw [norm_of_nonneg (by positivity),norm_eq_abs]
      calc _ ≤ (1+|u|)^(1/16:ℝ)*(r*C*c*(1+|u|)^(-(9/8):ℝ)) :=
            mul_le_mul_of_nonneg_left (hpow u) (by positivity)
        _ = r*C*c*((1+|u|)^(1/16:ℝ)*(1+|u|)^(-(9/8):ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add h₁]; norm_num
  have hbound (u : ℝ) : |g u| ≤ r*C*c := by
    refine (hpow u).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg u]) (by norm_num)
  have hhg (u v : ℝ) : |g u - g v| ≤ r*H*sqrt s*sqrt |u-v| := by
    rw [hg',hg',← mul_sub,abs_mul,abs_of_pos hr₀]
    have h₁ := hhol (s*u) (s*v)
    rw [← mul_sub,abs_mul,abs_of_pos hs₀,sqrt_mul hs₀.le] at h₁
    calc _ ≤ r*(H*(sqrt s*sqrt |u-v|)) := mul_le_mul_of_nonneg_left h₁ hr₀.le
      _ = _ := by ring
  have hint : Integrable g := by
    rw [funext hg']; exact (hgi.comp_mul_left' hs₀.ne').const_mul r
  have htr (p : ℝ) : ∫ u, cos (p*u)*g u = 2*a*((r/a)^2*Γ (r/a*p)) := by
    have h₁ : ∀ u : ℝ, cos (p*u)*g u = r*(cos (p/s*(s*u))*gamma Γ (s*u)) := by
      intro u
      rw [hg',show p/s*(s*u) = p*u by field_simp]; ring
    simp only [h₁]
    rw [integral_const_mul,Measure.integral_comp_mul_left
      (fun x => cos (p/s*x)*gamma Γ x) s,gamma_transform hΓi hΓe hΓ.continuous hgi,smul_eq_mul,
      abs_of_pos (by positivity),show p/s = r/a*p by rw [hs]; field_simp,hs]
    field_simp
  rw [← hr]
  refine ⟨r*C*c,r*H*sqrt s,∫ u, (1+|u|)^(1/16:ℝ)*|g u|,by positivity,by positivity,
    integral_nonneg fun u => by positivity,?_⟩
  rw [hg] at hcont hbound hhg hint hw htr ⊢
  refine ⟨hcont,fun u => ?_,hbound,hhg,hint,hw,le_rfl,htr⟩
  have h₁ := hg' (-u)
  rw [mul_neg,gamma_even Γ (s*u),← hg' u,hg] at h₁
  exact h₁

end Profile

end Kpz.ThermalPressure.Fejer
