import Kpz.ThermalPressure.GaussTest
import Kpz.ThermalPressure.RationalHierarchy
import Kpz.ThermalCells.CutCompare

/-!
# Spatial moments from the limiting profile

A two-point function that has the profile of the trace state on a dilated
line, with an error that is uniform over bounded rescaled times, has the
spatial moments of that profile. The upper bound on the current spectrum is
the only other input.
-/

noncomputable section

open Real Filter MeasureTheory SchwartzMap Set Kpz.Profile Kpz.ThermalTransport Kpz.Transport
open Kpz.LaxFamily Kpz.Lax
open scoped Topology Matrix

namespace Kpz.Yangian.RationalSquare
open Periodic Cells

/-- The upper bound for the spectrum of the current of a charge at finite temperature. -/
theorem physical_upper {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : ThermalHierarchy.Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (β : ℝ) (hv : V.act v ≠ 0) :
    UpperArc (Q.physicalCharge hc v β hv).spectrum.symm.currentMass :=
  Spectrum.symm_upper _ (HierarchyUpper.upper hc v β hv Q.hierarchy_estimates.1)

/-- The growth of the first spatial moment is that of the variance of the spin that crosses a cut,
measured on open chains. The volume limit is taken at each fixed time. -/
theorem cut_variance {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : ThermalHierarchy.Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (β : ℝ) (hv : V.act v ≠ 0) {a L : ℝ} (ha : 0 < a)
    (h : Tendsto (fun t : ℝ => (Q.physicalCharge hc v β hv).correlation.moment 1 t/t^(2*a))
      atTop (𝓝 L)) :
    Tendsto (fun t : ℝ => limUnder atTop
      (finiteTransfer (Q.cellEnergy hc) β (cellSpin (V.act v) m) t)/t^(2*a)) atTop
      (𝓝 (Q.susceptibility v (β • c)*L)) := by
  have h₁ : (Q.totalCharge hc v β hv).q = ∑ i, ((Q.cellLimit hc β).components (Q.cell_eq hc)
      (fun i : Fin m => inside i (V.act v)) (Q.cell_conserves v (Nat.le_of_succ_le hc))).q i := by
    rw [GibbsLimit.sum_components,GibbsLimit.probe_left,← cellSpin_sum]
    rfl
  have h₂ := Equilibrium.Balance.variance_compare _
    (by rw [GibbsLimit.sum_components]; exact Q.cell_positive hc v β hv)
    (Q.totalCharge hc v β hv) h₁ ha
    (c := Q.susceptibility v (β • c)*L) (((h.const_mul _)).congr fun t => ?_)
  · refine h₂.congr fun t => ?_
    rw [(cell_transfer_tendsto (Q := Q) hc v β hv t).limUnder_eq]
  · have h₃ := (Q.physicalCharge hc v β hv).dynamics.cut_identity
      (Q.physicalCharge hc v β hv).transform t
    rw [Q.physical_susceptibility hc v β hv] at h₃
    rw [← mul_div_assoc,← h₃]
    rfl

end Kpz.Yangian.RationalSquare

namespace Kpz.ThermalPressure.Pulse

lemma power_scale {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (t^(1/3:ℝ)*sqrt s)^2 = t^(2/3:ℝ)*s ∧
    s^(-(3/2):ℝ)*(t^(1/3:ℝ)*sqrt s)^3 = t := by
  have h₁ : (t^(1/3:ℝ))^3 = t := by
    rw [← rpow_natCast,← rpow_mul ht.le]; norm_num
  have h₂ : (sqrt s)^3 = s^(3/2:ℝ) := by
    rw [sqrt_eq_rpow,← rpow_natCast,← rpow_mul hs.le]; norm_num
  constructor
  · rw [mul_pow,sq_sqrt hs.le,← rpow_natCast,← rpow_mul ht.le]; norm_num
  · rw [mul_pow,h₁,h₂,mul_left_comm,← rpow_add hs]; norm_num

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}

/-- At the time `τN³` and on the spatial scale `N²`, the two-point function has the profile `Γ` on
a line dilated by `|τ|^{2/3} κ`, with a power of `N` as the rate, uniformly over bounded `τ`. -/
def HasProfile (Y : Correlation) (Γ : ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ (R : ℝ) (φ : 𝓢(ℝ,ℂ)), ∃ B δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ τ : ℝ, |τ| ≤ R →
    ∀ hs : |τ|^(2/3:ℝ)*κ ≠ 0,
    ‖(∑' x : ℤ, φ ((x:ℝ)/N^2)*(Y.C (τ*N^3) x:ℂ)) -
      (Y.χ:ℂ)*testLimit Γ (dilate (|τ|^(2/3:ℝ)*κ) hs φ)‖ ≤ B*N^(-δ)

variable {Y : Correlation} {X : Spectrum} {κ : ℝ}

/-- The limiting departure on the dilated line. -/
def dilated (Γ : ℝ → ℝ) (κ p : ℝ) : ℝ := 1 - response Γ (κ*p)

/-- The fractional moments of the dilated profile. -/
lemma dilated_moment (hκ : 0 < κ) (ℓ : ℝ) :
    (∫ p in Ioi 0, dilated Γ κ p*weight ℓ p)/momentNormalizer ℓ = κ^ℓ*momentCoefficient Γ ℓ := by
  have h₁ := Correlation.weight_dilate (inv_pos.mpr hκ) ℓ (fun p => 1 - response Γ p)
  have h₂ : (fun p => (1 - response Γ (p/κ⁻¹))*weight ℓ p) =
      fun p => dilated Γ κ p*weight ℓ p := by
    funext p; rw [dilated,div_inv_eq_mul,mul_comm p]
  rw [h₂,inv_rpow hκ.le,rpow_neg hκ.le,inv_inv] at h₁
  rw [h₁,momentCoefficient,mul_div_assoc]

/-- The Gaussian sums of a two-point function with the profile `Γ`. -/
lemma HasProfile.gauss_rate (h : HasProfile Y Γ κ) (hκ : 0 < κ) (hΓ : StrongLimit q Γ)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (hqt : Matrix.trace q = 0) (R : ℝ) :
    ∃ B δ N₀ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → 0 < s → s^(-(3/2):ℝ) ≤ R →
      N₀ ≤ t^(1/3:ℝ)*√s →
      |Y.gaussSum t (t^(2/3:ℝ)*s) - Y.χ*(1-gaussMean (dilated Γ κ) s)| ≤
        B*(t^(1/3:ℝ)*√s)^(-δ) := by
  obtain ⟨B,δ,hδ,h⟩ := h R gauss
  obtain ⟨N₀,h⟩ := eventually_atTop.mp h
  refine ⟨B,δ,N₀,hδ,fun t s ht hs hR hN => ?_⟩
  obtain ⟨N,hNe⟩ : ∃ N, N = t^(1/3:ℝ)*√s := ⟨_,rfl⟩
  obtain ⟨h₁,h₂⟩ := power_scale ht hs
  rw [← hNe] at hN h₁ h₂ ⊢
  have hτ : 0 < s^(-(3/2):ℝ) := rpow_pos_of_pos hs _
  have h₃ : |s^(-(3/2):ℝ)|^(2/3:ℝ)*κ = s⁻¹*κ := by
    rw [abs_of_pos hτ,← rpow_mul hs.le,show -(3/2)*(2/3) = (-1:ℝ) by norm_num,rpow_neg_one]
  have hr : 0 < s⁻¹*κ := by positivity
  have h₄ := h N hN (s^(-(3/2):ℝ)) (by rwa [abs_of_pos hτ]) (by rw [h₃]; exact hr.ne')
  simp only [h₃] at h₄
  rw [h₁,h₂,testLimit_gauss hΓ hd hq h₀ hqt hr] at h₄
  have h₅ : gaussMean (fun p => 1 - response Γ (s⁻¹*κ*p)) 1 = gaussMean (dilated Γ κ) s := by
    have := gaussMean_scale (dilated Γ κ) hs 1
    rw [mul_one] at this
    rw [← this]
    congr 1
    funext p
    rw [dilated,show s⁻¹*κ*p = κ*(p/s) by rw [div_eq_mul_inv]; ring]
  have h₆ : ∑' x : ℤ, gauss ((x:ℝ)/(t^(2/3:ℝ)*s))*(Y.C t x:ℂ) =
      (Y.gaussSum t (t^(2/3:ℝ)*s):ℂ) := by
    unfold Correlation.gaussSum
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun x => ?_
    rw [gauss_apply,← Complex.ofReal_mul,div_div,mul_comm (t^(2/3:ℝ)*s) 2]
  rwa [h₅,h₆,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs] at h₄

/-- **The spatial moments of a two-point function with the profile `Γ`.** -/
theorem HasProfile.moment_tendsto (h : HasProfile Y Γ κ) (hκ : 0 < κ) (hf : Y.HasTransform X.S)
    (hA : UpperArc X.currentMass) (hΓ : StrongLimit q Γ) (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0)
    (hqt : Matrix.trace q = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    Tendsto (fun t : ℝ => Y.moment ℓ t/t^(2*ℓ/3)) atTop (𝓝 (κ^ℓ*momentCoefficient Γ ℓ)) := by
  have hb := hΓ.response_bounds hd hq h₀ hqt
  obtain ⟨D,hD,hu⟩ := hΓ.bounded hd hq h₀ hqt
  have hMm : Measurable (dilated Γ κ) := by
    have := hΓ.response_continuous.measurable
    unfold dilated; fun_prop
  obtain ⟨B,δ,N₀,hδ,hk⟩ := h.gauss_rate hκ hΓ hd hq h₀ hqt 1
  have hlim := Y.moment_limit hf hA (M := dilated Γ κ) (A := max 2 (κ^2*D)) hMm
    (fun p => by unfold dilated; linarith [(abs_le.mp (hb (κ*p))).2])
    (B := |B|) (η := δ/3) (by positivity) (fun p => ?_) (fun p => ?_) (fun s hs => ?_) ?_ hℓ hℓ'
  · rw [← dilated_moment hκ]
    exact hlim
  · unfold dilated
    exact le_trans (by linarith [(abs_le.mp (hb (κ*p))).1]) (le_max_left _ _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg p))
    rw [dilated,response,sub_sub_cancel]
    calc _ ≤ (κ*p)^2*D := mul_le_mul_of_nonneg_left (hu _) (sq_nonneg _)
      _ = _ := by ring
  · obtain ⟨B,δ,N₀,hδ,hk⟩ := h.gauss_rate hκ hΓ hd hq h₀ hqt (s^(-(3/2):ℝ))
    have h₁ : Tendsto (fun t : ℝ => t^(1/3:ℝ)*√s) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).atTop_mul_const (sqrt_pos.mpr hs)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h₂ : Tendsto (fun t : ℝ => B*(t^(1/3:ℝ)*√s)^(-δ)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hδ).comp h₁).const_mul B
      rwa [mul_zero] at this
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h₂
    filter_upwards [eventually_gt_atTop (0:ℝ),h₁.eventually_ge_atTop N₀] with t ht hN
    exact hk t s ht hs le_rfl hN
  · filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop
      (show (0:ℝ) < 1/3 by norm_num)).eventually_ge_atTop N₀] with t ht hN s hs
    have ht₀ : 0 < t := by linarith
    have hs₀ : 0 < s := by linarith
    have h₁ : 1 ≤ √s := one_le_sqrt.mpr hs
    have h₂ : 0 < t^(1/3:ℝ) := rpow_pos_of_pos ht₀ _
    have h₃ : t^(1/3:ℝ) ≤ t^(1/3:ℝ)*√s := le_mul_of_one_le_right h₂.le h₁
    refine (hk t s ht₀ hs₀ (rpow_le_one_of_one_le_of_nonpos hs (by norm_num))
      (hN.trans h₃)).trans ?_
    refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
    refine (rpow_le_rpow_of_nonpos h₂ h₃ (by linarith)).trans (le_of_eq ?_)
    rw [← rpow_mul ht₀.le]
    congr 1
    ring

end Kpz.ThermalPressure.Pulse
