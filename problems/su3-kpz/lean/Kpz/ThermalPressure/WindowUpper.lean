import Kpz.ThermalPressure.CellVariance
import Kpz.ThermalCells.ArcTransfer

/-!
# Upper bounds for the spatial moments of every flow

The spin of a chain of rectangular sites spreads at most over the distance
`√t + (|b| t)^{2/3}`, up to a power of the logarithm of the time. Here `b` is
the time factor of the flow in its Gibbs state. If the time factor vanishes,
the spreading is therefore diffusive up to logarithms.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalHierarchy Kpz.Profile Kpz.Singlet Filter MeasureTheory
open Kpz.ThermalPressure.Pulse Kpz.Transport
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.ThermalDefect Kpz.ThermalDefect.Slots
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter Kpz.Profile.Scatter.RectangleModule
open Kpz.Profile.Scatter.Cell
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

namespace Spectrum
variable (X : Spectrum)

/-- A bound for the current at all frequencies above `1/t` gives a bound for the variance at the
time `t`, with the loss of one logarithm. -/
theorem variance_of_mass {t T V B : ℝ} (ht : 0 < t) (htT : t ≤ T) (hT : 1 ≤ T) (hV : 0 ≤ V) {k : ℝ}
    (h : ∀ s, 0 < s → s ≤ t → X.currentMass k s⁻¹ ≤ V/s^2) (hB : (X.I k).real Set.univ ≤ B) :
    X.variance k t ≤ 32*(1+Real.log T)*V + 4*B := by
  obtain ⟨n,hn⟩ : ∃ n, n = ⌈Real.log T/Real.log 2⌉₊ := ⟨_,rfl⟩
  have hl := Real.log_two_gt_d9
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT
  have h₁ : t ≤ 2^n := by
    refine htT.trans ?_
    rw [← Real.log_le_log_iff (by linarith) (by positivity),Real.log_pow]
    have := Nat.le_ceil (Real.log T/Real.log 2)
    rw [← hn,div_le_iff₀ (by linarith)] at this
    exact this
  have h₂ : ((n:ℝ)+1) ≤ 2*(1+Real.log T) := by
    have h₃ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log T/Real.log 2)).le
    rw [← hn] at h₃
    have h₄ : Real.log T/Real.log 2 ≤ 2*Real.log T := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  refine (X.variance_dyadic k ht h₁).trans (add_le_add ?_ (by linarith))
  have h₃ (j : ℕ) : 16*t^2*(1/4)^j*X.currentMass k (2^j/t) ≤ 16*V := by
    have h₄ := h (t/2^j) (by positivity) (div_le_self ht.le (one_le_pow₀ (by norm_num)))
    rw [inv_div] at h₄
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans (le_of_eq ?_)
    have h₅ : ((2:ℝ)^j)^2 = 4^j := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    have h₆ : (0:ℝ) < 4^j := by positivity
    rw [div_pow t,h₅,one_div,inv_pow]
    field_simp
  refine (Finset.sum_le_sum fun j _ => h₃ j).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  nlinarith

end Spectrum

/-- A bound for the variance at every momentum gives a bound for the spatial moments. -/
theorem Correlation.moment_upper (Y : Correlation) {X : Spectrum} (hf : Y.HasTransform X.S) {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 2) : ∃ C : ℝ, 0 < C ∧ ∀ t s a : ℝ, 0 < a → |t| = s →
      (∀ k, X.variance k s ≤ a^2) → Y.moment p t ≤ C*a^p := by
  obtain ⟨B,hB⟩ := X.spinBound
  obtain ⟨D,hD⟩ : ∃ D, D = max (1/2) B := ⟨_,rfl⟩
  have hD₀ : 1/2 ≤ D := by rw [hD]; exact le_max_left _ _
  have hdep (k : ℝ) {t s a : ℝ} (hs : |t| = s) (h : ∀ k, X.variance k s ≤ a^2) :
      X.departure k t ≤ D*min ((a*k)^2) 2 := by
    have h₁ : X.departure k t = X.departure k s := by
      unfold Spectrum.departure
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      rw [← hs]
      rcases abs_choice t with h | h <;> rw [h]
      rw [mul_neg,Real.cos_neg]
    rw [mul_min_of_nonneg _ _ (by linarith)]
    refine le_min ?_ ((X.departure_le_mass k t).trans (mul_le_mul_of_nonneg_right
      ((hB k).trans (by rw [hD]; exact le_max_right _ _)) (by norm_num)))
    rw [h₁,X.departure_variance]
    calc _ ≤ k^2/2*a^2 := by
          have := X.variance_nonneg k s
          have := Dk_sq_le k
          have := h k
          gcongr
      _ = 1/2*(a*k)^2 := by ring
      _ ≤ _ := by gcongr
  rcases hp'.eq_or_lt with rfl | hp₂
  · refine ⟨2*D,by linarith,fun t s a ha hs h => ?_⟩
    have hb : ∀ᶠ k in 𝓝[≠] (0:ℝ), X.departure k t / k^2 ≤ D*a^2 := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      have hk₀ : k ≠ 0 := hk
      rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow]
      exact (hdep k hs h).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by linarith))
    have h₁ := le_of_tendsto (Y.tendsto_second hf t) hb
    rw [Real.rpow_two]
    linarith
  have hnorm := momentNormalizer_pos hp hp₂
  refine ⟨max (D*(∫ k in Set.Ioi 0, kernelMajorant p k)/momentNormalizer p) 1,
    zero_lt_one.trans_le (le_max_right ..),fun t s a ha hs h => ?_⟩
  have hu := (fractional_upper hp hp₂ ha (Y.continuous_departure hf t).measurable
    (fun k => X.departure_nonneg k t) (fun k => hdep k hs h)).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ 1) (Real.rpow_nonneg ha.le _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hnorm,mul_comm (Y.moment _ _),Y.moment_formula hf hp hp₂]
  exact hu

end Kpz.ThermalTransport

namespace Kpz.ThermalPressure.Kernel

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) {c : Flows}

/-- **The variance of the integrated current at a site.** The scale `M` satisfies `t ≤ M⁴`
and `|J| t ≤ M³`, where `J` is the time factor. -/
theorem siteVariance_upper (hc : Periodic.width c + 1 ≤ m) {β : ℝ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ k M t : ℝ, 4 ≤ M → 0 < t → t ≤ M^4 → |flowTime hS D c β| *t ≤ M^3 →
      (siteCharges hS D hc β hv).spectrum.symm.variance k t ≤ K*(M^4*(1+Real.log M)^15) := by
  obtain ⟨K,hK,h⟩ := cell_variance hS D hc hv
  obtain ⟨C,hC,hcomp⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ k w : ℝ,
      (siteCharges hS D hc β hv).spectrum.currentMass k w ≤
        2*(m:ℝ)^2*(cellCharges hS D hc β hv).spectrum.currentMass (m*k) w + C*w^2 := by
    obtain ⟨C,hC,h₁⟩ := Equilibrium.Balance.current_comparison
      (((chain hS D).cellLimit hc β).components
        ((chain hS D).cell_eq hc)
        (fun i : Fin m => inside i ((spin hS D).act v))
        ((chain hS D).cell_conserves v
          (Nat.le_of_succ_le hc)))
      (cellCharges hS D hc β hv) (by
        rw [GibbsLimit.sum_components,GibbsLimit.probe_left,← cellSpin_sum]; rfl)
      (by rw [GibbsLimit.sum_components]
          exact (chain hS D).cell_positive hc v β
            (site_act hS D hv))
    exact ⟨C,hC,fun k w => (h₁ k w).1⟩
  obtain ⟨B,hB₀,hB⟩ := (siteCharges hS D hc β hv).spectrum.symm.currentBound
  refine ⟨128*(4*m^2*K+C)+4*B,by positivity,fun k M t hM ht htM hJ => ?_⟩
  have hM₀ : 0 < M := by linarith
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  obtain ⟨Y,hY⟩ : ∃ Y, Y = M^4*(1+Real.log M)^14 := ⟨_,rfl⟩
  have hY₁ : 1 ≤ Y := by
    rw [hY]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hcell (l s : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      (cellCharges hS D hc β hv).spectrum.currentMass l s⁻¹ ≤ 2*(K*Y)/s^2 := by
    have h₁ := (cellCharges hS D hc β hv).spectrum.mass_le_variance l hs
    have h₂ := h l M s hM hs.le (hst.trans htM)
      ((mul_le_mul_of_nonneg_left hst (abs_nonneg _)).trans hJ)
    rw [← hY] at h₂
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hsite (l s : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      (siteCharges hS D hc β hv).spectrum.currentMass l s⁻¹ ≤ (4*m^2*K+C)*Y/s^2 := by
    refine (hcomp l s⁻¹).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (hcell (m*l) s hs hst) (by positivity : 0 ≤ 2*(m:ℝ)^2)
    have h₂ : C*s⁻¹^2 ≤ C*Y/s^2 := by
      rw [inv_pow,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hC hY₁) (by positivity)
    calc _ ≤ 2*(m:ℝ)^2*(2*(K*Y)/s^2) + C*Y/s^2 := add_le_add h₁ h₂
      _ = _ := by ring
  have h₁ := (siteCharges hS D hc β hv).spectrum.symm.variance_of_mass (k := k) (T := M^4)
    (V := (4*m^2*K+C)*Y) ht htM (one_le_pow₀ (by linarith)) (by positivity) (fun s hs hst => by
      rw [Spectrum.symm_currentMass]
      linarith [hsite k s hs hst,hsite (-k) s hs hst]) (hB k)
  refine h₁.trans ?_
  rw [Real.log_pow]
  push_cast
  have h₂ : 1 ≤ (1+Real.log M)*Y := one_le_mul_of_one_le_of_one_le (by linarith) hY₁
  have h₃ : M^4*(1+Real.log M)^15 = (1+Real.log M)*Y := by rw [hY]; ring
  rw [h₃]
  have h₄ : 0 ≤ (4*m^2*K+C)*Y := by positivity
  calc _ ≤ 32*(4*(1+Real.log M))*((4*m^2*K+C)*Y) + 4*B*((1+Real.log M)*Y) := by
        refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) h₂)
        refine mul_le_mul_of_nonneg_right ?_ h₄
        linarith
    _ = _ := by ring

/-- The scale `M` for the time `t` and the time factor `b`. -/
lemma window_scale {b t : ℝ} (hb : 0 ≤ b) (ht : 1 ≤ t) :
    ∃ M : ℝ, 4 ≤ M ∧ t ≤ M^4 ∧ b*t ≤ M^3 ∧
      M^2 ≤ 50*(Real.sqrt t + (b*t)^(2/3:ℝ)) ∧
      1 + Real.log M ≤ (23+10*b)*Real.log (2+t) := by
  have ht₀ : 0 < t := by linarith
  have hbt : 0 ≤ b*t := by positivity
  obtain ⟨x,hx⟩ : ∃ x, x = Real.sqrt (Real.sqrt t) := ⟨_,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y, y = (b*t)^(1/3:ℝ) := ⟨_,rfl⟩
  have hx₀ : 0 ≤ x := by rw [hx]; positivity
  have hy₀ : 0 ≤ y := by rw [hy]; positivity
  have hx₂ : x^2 = Real.sqrt t := by rw [hx]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hx₄ : x^4 = t := by
    rw [show x^4 = (x^2)^2 by ring,hx₂,Real.sq_sqrt ht₀.le]
  have hy₂ : y^2 = (b*t)^(2/3:ℝ) := by
    rw [hy,← Real.rpow_natCast,← Real.rpow_mul hbt]; norm_num
  have hy₃ : y^3 = b*t := by
    rw [hy,← Real.rpow_natCast,← Real.rpow_mul hbt]; norm_num
  have hx₁ : 1 ≤ x := by
    by_contra h
    have := pow_lt_one₀ hx₀ (not_le.mp h) (n := 4) (by norm_num)
    linarith
  have hM : 4+x+y ≤ 5*(x+y) := by linarith
  refine ⟨4+x+y,by linarith,?_,?_,?_,?_⟩
  · rw [← hx₄]
    exact pow_le_pow_left₀ hx₀ (by linarith) 4
  · rw [← hy₃]
    exact pow_le_pow_left₀ hy₀ (by linarith) 3
  · rw [← hx₂,← hy₂]
    calc _ ≤ (5*(x+y))^2 := pow_le_pow_left₀ (by positivity) hM 2
      _ = 25*(x+y)^2 := by ring
      _ ≤ 25*(2*(x^2+y^2)) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (x-y)]) (by norm_num)
      _ = _ := by ring
  · have hxt : x ≤ t := by rw [← hx₄]; exact le_self_pow₀ hx₁ (by norm_num)
    have hyt : y ≤ 1+b*t := by
      rw [← hy₃]
      rcases le_total y 1 with h | h
      · linarith [pow_nonneg hy₀ 3]
      · linarith [le_self_pow₀ h (show 3 ≠ 0 by norm_num)]
    obtain ⟨G,hG⟩ : ∃ G, G = 5*(2+b) := ⟨_,rfl⟩
    have hG₀ : 0 < G := by rw [hG]; positivity
    have h₁ : 4+x+y ≤ G*(2+t) := by
      refine hM.trans ?_
      rw [hG,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      nlinarith
    have h₂ : 0 < 4+x+y := by positivity
    have h₃ := Real.log_le_log h₂ h₁
    rw [Real.log_mul hG₀.ne' (by linarith)] at h₃
    have h₄ : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hG₀).trans (by linarith)
    have h₅ : 1 ≤ Real.log (2+t) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    rw [show 23+10*b = 3+2*G by rw [hG]; ring]
    nlinarith

/-- **The upper bound for the spatial moments of every flow at every inverse temperature.** The
spin spreads at most over the distance `√t + (|b|t)^{2/3}`, up to a power of the logarithm, where
`b` is the time factor. -/
theorem flow_moment_upper (hc : Periodic.width c + 1 ≤ m) (β : ℝ) {v : Fin n → ℝ}
    (hv : v ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → (siteCharges hS D hc β hv).correlation.moment ℓ t ≤
      C*((Real.sqrt t + (|flowTime hS D c β| *t)^(2/3:ℝ))*Real.log (2+t)^8)^ℓ := by
  obtain ⟨K,hK,h⟩ := siteVariance_upper hS D hc (β := β) hv
  obtain ⟨A,hA,hmom⟩ := (siteCharges hS D hc β hv).correlation.moment_upper
    (siteCharges hS D hc β hv).transform hℓ hℓ'
  obtain ⟨b,hb⟩ : ∃ b, b = |flowTime hS D c β| := ⟨_,rfl⟩
  have hb₀ : 0 ≤ b := by rw [hb]; exact abs_nonneg _
  obtain ⟨E,hE⟩ : ∃ E : ℝ, E = 23+10*b := ⟨_,rfl⟩
  have hE₀ : 0 < E := by rw [hE]; positivity
  refine ⟨A*(Real.sqrt K*50*E^8)^ℓ,by positivity,fun t ht => ?_⟩
  have ht₀ : 0 < t := by linarith
  obtain ⟨M,hM,h₁,h₂,h₃,h₄⟩ := window_scale hb₀ ht
  rw [← hE] at h₄
  rw [← hb]
  obtain ⟨W,hW⟩ : ∃ W, W = Real.sqrt t + (b*t)^(2/3:ℝ) := ⟨_,rfl⟩
  obtain ⟨Λ,hΛ⟩ : ∃ Λ, Λ = Real.log (2+t) := ⟨_,rfl⟩
  rw [← hW] at h₃ ⊢
  rw [← hΛ] at h₄ ⊢
  have hW₀ : 0 < W := by rw [hW]; positivity
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hΛ₀ : 0 < Λ := pos_of_mul_pos_right (by linarith : 0 < E*Λ) hE₀.le
  rw [hb] at h₂
  refine (hmom t t (Real.sqrt K*50*E^8*(W*Λ^8)) (by positivity) (abs_of_pos ht₀)
    (fun k => (h k M t hM ht₀ h₁ h₂).trans ?_)).trans (le_of_eq ?_)
  · have h₅ : (1+Real.log M)^15 ≤ (E*Λ)^16 :=
      (pow_le_pow_right₀ (by linarith) (by norm_num)).trans
        (pow_le_pow_left₀ (by linarith) h₄ 16)
    have h₆ : M^4 ≤ (50*W)^2 := by
      calc M^4 = (M^2)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h₃ 2
    calc _ ≤ K*((50*W)^2*(E*Λ)^16) := by gcongr
      _ = Real.sqrt K^2*((50*W)^2*(E*Λ)^16) := by rw [Real.sq_sqrt hK.le]
      _ = _ := by ring
  · rw [Real.mul_rpow (by positivity) (by positivity)]; ring

end Kpz.ThermalPressure.Kernel
