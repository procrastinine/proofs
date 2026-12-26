import Kpz.ThermalTransport.ProfileRate
import Kpz.ThermalPressure.UniformRate
import Kpz.ThermalPressure.CellFold
import Kpz.ThermalPressure.MotionRegular

/-!
# The profile at every momentum

For a flow with a nonzero time factor the change of the correlation function at the time `N³`,
divided by the square of the momentum factor, converges to the profile of the trace state on a
dilated line. The error is a power of `N`, uniformly over the whole Brillouin zone
(`uniform_profile`). At the momentum zero the quotient is the second moment. The doubling defect of
the asymmetry is smaller than the variance by a power of `N` (`uniform_doubling`), because the limit
is symmetric under reflections.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

/-- The variances of two charges agree at every momentum if their two-point functions are
proportional. -/
lemma Charge.variance_congr {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {E : Equilibrium H} {E' : Equilibrium H'} (Q : Charge E) (Q' : Charge E') {a : ℝ} (ha : a ≠ 0)
    (h : ∀ t x, Q'.correlation.C t x = a*Q.correlation.C t x) (k t : ℝ) :
    Q'.spectrum.symm.variance k t = Q.spectrum.symm.variance k t := by
  exact congrFun (Continuous.ext_on Dk_dense (Q'.symm_continuous t) (Q.symm_continuous t) fun k hk =>
    Correlation.variance_congr Q.transform Q'.transform ha h k t hk) k

lemma Charge.doubling_congr {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {E : Equilibrium H} {E' : Equilibrium H'} (Q : Charge E) (Q' : Charge E') {a : ℝ} (ha : a ≠ 0)
    (h : ∀ t x, Q'.correlation.C t x = a*Q.correlation.C t x) (k t : ℝ) :
    Q'.spectrum.symm.doubling k t = Q.spectrum.symm.doubling k t := by
  have hχ : Q'.correlation.χ = a*Q.correlation.χ := by
    unfold Correlation.χ
    rw [← tsum_mul_left]
    exact tsum_congr (h 0)
  have hsum (k t : ℝ) : (∑' x : ℤ, Real.sin (k*x)*Q'.correlation.C t x)/Q'.correlation.χ =
      (∑' x : ℤ, Real.sin (k*x)*Q.correlation.C t x)/Q.correlation.χ := by
    rw [hχ]
    simp only [h,mul_left_comm _ a]
    rw [tsum_mul_left,mul_div_mul_left _ _ ha]
  refine congrFun (Continuous.ext_on Dk_dense (Q'.doubling_continuous t) (Q.doubling_continuous t)
    fun k hk => ?_) k
  have h₁ := Q'.spectrum.symm.doubling_sine k t
  have h₂ := Q.spectrum.symm.doubling_sine k t
  rw [Q'.sine_transform,Q'.sine_transform,neg_div,neg_div,hsum,hsum] at h₁
  rw [Q.sine_transform,Q.sine_transform,neg_div,neg_div] at h₂
  have h₃ : Dk k^2/2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hk) two_ne_zero
  exact mul_left_cancel₀ h₃ (h₁.trans h₂.symm)

end Kpz.ThermalTransport

namespace Kpz.ThermalPressure.Kernel
open Joint

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))

/-- The uniform estimates for a charge whose sum over a cell is a unit vector. -/
lemma unit_uniform [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) {m : ℕ} [NeZero m]
    {c : Flows} (hc : Periodic.width c + 1 ≤ m) {β : ℝ} (hb : Periodic.width (β • c) + 1 ≤ m)
    (h₁ : Periodic.width unitFlow + 1 ≤ m) (hJ : flowTime hS D c β ≠ 0) {v : Fin n → ℝ}
    (hv : v ≠ 0)
    (he : ‖cellCharge hS D hb (gibbsState _ ((chain hS D).cellLimit hc β) hb) v‖ = 1) :
    (∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |p| ≤ Real.pi*N^2 →
      |(siteCharges hS D hc β hv).spectrum.symm.variance (p/N^2) (N^3)/(2*N^4) -
        flowScale hS D c β^2*Γ (flowScale hS D c β*p)| ≤ K*N^(-η)) ∧
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |p| ≤ Real.pi*N^2 →
      |(siteCharges hS D hc β hv).spectrum.symm.doubling (p/N^2) (N^3)/(2*N^4)| ≤ K*N^(-η) := by
  obtain ⟨F,T,hF,hE,hT,hR⟩ := exterior_data hS D
  obtain ⟨X⟩ := rows_exist hS D
    (registers F) hb (gibbsState _ ((chain hS D).cellLimit hc β) hb) hv
  obtain ⟨C,hC,htemp⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ((chain hS D).cellLimit hc β).equilibrium.Tempered (cellCharges hS D hc β hv).j C 2 :=
    GibbsLimit.charge_tempered _ (cellSpin_star (LaxFamily.Rep.act_herm _ v)) _ _
  obtain ⟨Y,hY⟩ : ∃ Y : Motion X c, Y = gibbsMotion X hv := ⟨_,rfl⟩
  obtain ⟨B,hB,htemp⟩ : ∃ B : Charge Y.E, B.q = cellCharge hS D hb
      (gibbsState _ ((chain hS D).cellLimit hc β) hb) v ∧ Y.E.Tempered B.j C 2 := by
    rw [hY]
    exact ⟨GibbsLimit.absorbedCharge _ (energy_multiple _ hc hb) (cellCharges hS D hc β hv),
      GibbsLimit.absorbedCharge_q _ (energy_multiple _ hc hb) _ rfl,
      GibbsLimit.absorbedCharge_tempered _ (energy_multiple _ hc hb) _ htemp⟩
  obtain ⟨U,hU⟩ : ∃ U, U = siteCharges hS D hc β hv := ⟨_,rfl⟩
  have hUC (t : ℝ) (x : ℤ) : U.correlation.C t x = Y.correlation t x := by
    rw [hU,hY]
    refine Eq.trans ?_ (gibbs_correlation hS D hc _ X hv t x).symm
    exact (spinCorrelation_site hS D hc hc β hv t x).symm
  obtain ⟨Q,K,y₀,hK,hy₀,hreg⟩ := motion_regular hF hE hT hc (gibbsWeight hF hT hc β hb) X hv
    (hR v) he Y B hB hC htemp
  obtain ⟨hcell,hcell',a,δ,K',hδ,hK',hlim⟩ := motion_coefficients hd₂ hΓ hq hq₀ hqt hF hE hT hc
    (gibbsWeight hF hT hc β hb) X hv h₁ (hR v) he Y B hB U.transform U.sine_transform U.doubling_continuous hUC
  have hJ₁ : (gibbsWeight hF hT hc β hb).J = flowTime hS D c β := flowTime_factor hS D hc β
  rw [hJ₁,siteSpace_factor] at hlim
  obtain ⟨J,hJd⟩ : ∃ J, J = spaceRate hS D (β • c) := ⟨_,rfl⟩
  have hJ₀ : 0 < J := by rw [hJd]; exact spaceRate_pos hS D _
  rw [← hJd] at hlim
  obtain ⟨χ₀,hχ₀⟩ : ∃ χ, χ = chi (S.V.act (Real.sqrt 2 • v)) := ⟨_,rfl⟩
  have hχ₀' : 0 < χ₀ := by
    rw [hχ₀]
    exact chi_pos (S.V.act_herm _)
      (S.V.act_ne_zero S.cV_pos _ (smul_ne_zero (by positivity) hv))
  rw [← hχ₀] at hlim
  have hχ' : U.correlation.χ = χ₀*J := by
    rw [hU,hχ₀,hJd,charge_variance hS]
    exact ((chain hS D).physical_susceptibility hc v β (site_act hS D hv)).trans
      (susceptibility_factor hS D hv _)
  obtain ⟨Bg,Hg,Mg,hBg,hHg,hMg,hgc,hge,hgB,hgH,hgi,hgw,hgM,hgG⟩ :=
    Fejer.scaled_covariance hΓ hd₂ hq hq₀ hqt hJ₀ hJ
  have hℓ : flowScale hS D c β = |flowTime hS D c β|^(2/3:ℝ)/J := by rw [hJd]; rfl
  rw [← hℓ] at hgG
  rw [← hU]
  refine ⟨?_,?_⟩
  swap
  · -- the doubling defect
    obtain ⟨Q,K,y₀,hK,hy₀,hreg⟩ := motion_pair hF hE hT hc (gibbsWeight hF hT hc β hb) X hv
      (hR v) he Y B hB hC htemp
    obtain ⟨A,hA,hW⟩ := U.spectrum.symm.doubling_factor
    have h := Fejer.uniform_estimate (m := m) (V := fun k t => B.spectrum.symm.doubling k t)
      (W := fun k t => U.spectrum.symm.doubling k t) (g := fun _ => 0) (G := fun _ => 0) (C := 0)
      (B := 0) (H := 0) (M := 0) (K := 2*K) (K' := K') (y₀ := y₀) (Q := Q) (a := a)
      B.correlation.χ_pos hχ₀' hJ₀ hχ' le_rfl le_rfl le_rfl hA le_rfl (by positivity) hK'.le hδ
      B.doubling_continuous B.doubling_periodic ?_ ?_ ?_ continuous_const (fun _ => rfl)
      (fun _ => by simp) (fun _ _ => by simp) (integrable_zero _ _ _) (by simp) (by simp)
      (fun _ => by simp) (fun _ => by simp) (fun t θ => doubling_fold B U (hcell' t) θ) hW
    · simpa only [sub_zero] using h
    · intro N y t k k' hy hyN hlog ht htN hk hk'
      have h₂ (k k' : ℝ) (hk : |k| ≤ Real.pi) (hk' : |k'| ≤ Real.pi) :
          |B.spectrum.doubling k t - B.spectrum.doubling k' t| ≤
            2*(K*(N^4/y + N^6*y^Q*|k-k'|)) := by
        have b₁ := abs_le.mp
          (hreg N y (t/2) t k k' hy hyN hlog (by linarith) (by linarith) htN hk hk')
        have b₂ := abs_le.mp
          (hreg N y (t/2) (t/2) k k' hy hyN hlog (by linarith) le_rfl (by linarith) hk hk')
        have b₃ := abs_le.mp (hreg N y t t k k' hy hyN hlog ht le_rfl htN hk hk')
        rw [Spectrum.pair_same,Spectrum.pair_same] at b₂ b₃
        rw [Spectrum.doubling_pair,Spectrum.doubling_pair,abs_le]
        constructor <;> linarith [b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2]
      have b₁ := abs_le.mp (h₂ k k' hk hk')
      have h₃ := h₂ (-k) (-k') (by rwa [abs_neg]) (by rwa [abs_neg])
      rw [show -k - -k' = -(k-k') by ring,abs_neg] at h₃
      have b₂ := abs_le.mp h₃
      simp only [Spectrum.symm_doubling]
      rw [abs_le]
      constructor <;> linarith [b₁.1,b₁.2,b₂.1,b₂.2]
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN₀ j
      rw [Fejer.cosine_zero (B.spectrum.symm_doubling_odd _),mul_zero,zero_div,mul_zero,zero_div,
        sub_zero,abs_zero]
      positivity
    · filter_upwards [hlim,eventually_gt_atTop (0:ℝ)] with N hN hN₀ j
      have h₂ := (hN 1 ((j:ℤ)*m)).2
      have h₃ := hcell' (N^3) j
      have hx : (((j:ℤ)*(m:ℤ):ℤ):ℝ)/N^2 = j*(m/N^2) := by push_cast; ring
      have hx₀ : (0:ℝ) ≤ j*(m/N^2) := by positivity
      rw [one_mul,hx,abs_one,abs_of_nonneg hx₀,div_mul_eq_mul_div,← h₃,
        ← div_mul_eq_mul_div] at h₂
      rw [show 2+(j:ℝ)*(m/N^2) = 1+(j:ℝ)*(m/N^2)+1 by ring]
      exact h₂
  obtain ⟨A,hA,hW⟩ := U.spectrum.symm.variance_factor
  refine Fejer.uniform_estimate (m := m) (V := fun k t => B.spectrum.symm.variance k t)
    (W := fun k t => U.spectrum.symm.variance k t) (C := 2) (K := K) (K' := K') (y₀ := y₀) (Q := Q)
    (a := a)
    B.correlation.χ_pos hχ₀' hJ₀ hχ' hBg hHg hMg hA (by norm_num) hK.le hK'.le hδ
    B.symm_continuous B.symm_periodic ?_ ?_ ?_ hgc hge hgB hgH hgi hgw hgM hgG ?_ ?_
    (fun k t => by rw [abs_of_nonneg (hW k t).1]; exact (hW k t).2)
  · intro N y t k k' hy hyN hlog ht htN hk hk'
    have h₂ := hreg N y t k k' hy hyN hlog ht htN hk hk'
    have h₃ := hreg N y t (-k) (-k') hy hyN hlog ht htN (by rwa [abs_neg]) (by rwa [abs_neg])
    rw [show -k - -k' = -(k-k') by ring,abs_neg] at h₃
    simp only [Spectrum.symm_variance]
    rw [← sub_div,abs_div,abs_two,div_le_iff₀ two_pos,add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith)
  · filter_upwards [hlim,eventually_gt_atTop (0:ℝ)] with N hN hN₀ j
    have h₂ := (hN 1 ((j:ℤ)*m)).1
    have h₃ := hcell (N^3) j
    have hx : (((j:ℤ)*(m:ℤ):ℤ):ℝ)/N^2 = j*(m/N^2) := by push_cast; ring
    have hx₀ : (0:ℝ) ≤ j*(m/N^2) := by positivity
    rw [one_mul,mul_one,hx,abs_one,abs_of_nonneg hx₀,div_mul_eq_mul_div,← h₃,
      ← div_mul_eq_mul_div] at h₂
    rw [show 2+(j:ℝ)*(m/N^2) = 1+(j:ℝ)*(m/N^2)+1 by ring]
    exact h₂
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN₀ j
    rw [Fejer.sine_zero (B.symm_even _),mul_zero,zero_div,abs_zero]
    positivity
  · intro x
    have h₂ := hΓ.response_bounds hd₂ hq hq₀ hqt (flowScale hS D c β*x)
    have h₃ := hΓ.nonneg (flowScale hS D c β*x)
    have h₄ := (abs_le.mp h₂).1
    unfold Kpz.Profile.response at h₄
    rw [abs_of_nonneg (by positivity)]
    linarith [show x^2*(flowScale hS D c β^2*Γ (flowScale hS D c β*x)) =
      (flowScale hS D c β*x)^2*Γ (flowScale hS D c β*x) by ring]
  · exact fun t θ => motion_fold B U (hcell t) θ

/-- The uniform estimates for an arbitrary cell length and an arbitrary direction of the charge. -/
lemma site_uniform [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) {m : ℕ} [NeZero m]
    {c : Flows} (hc : Periodic.width c + 1 ≤ m) {β : ℝ} (hJ : flowTime hS D c β ≠ 0)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    (∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |p| ≤ Real.pi*N^2 →
      |(siteCharges hS D hc β hv).spectrum.symm.variance (p/N^2) (N^3)/(2*N^4) -
        flowScale hS D c β^2*Γ (flowScale hS D c β*p)| ≤ K*N^(-η)) ∧
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |p| ≤ Real.pi*N^2 →
      |(siteCharges hS D hc β hv).spectrum.symm.doubling (p/N^2) (N^3)/(2*N^4)| ≤ K*N^(-η) := by
  have hw := smul_width c β
  have hk : Periodic.width c + 1 ≤ Periodic.width c + 3 := by omega
  have hb : Periodic.width (β • c) + 1 ≤ Periodic.width c + 3 := by omega
  have h₁ : Periodic.width unitFlow + 1 ≤ Periodic.width c + 3 := by
    have := single_width 1
    change Periodic.width (Finsupp.single 0 1) + 1 ≤ _
    omega
  obtain ⟨r,w,hr₀,hw₀,hvw,hw₁⟩ := unit_direction hS D hb (gibbsState _
    ((chain hS D).cellLimit hk β) hb) hv
  have h := unit_uniform hS D hd₂ hΓ hq hq₀ hqt hk hb h₁ hJ hw₀ hw₁
  have hcorr (t : ℝ) (x : ℤ) : (siteCharges hS D hc β hv).correlation.C t x =
      r^2*(siteCharges hS D hk β hw₀).correlation.C t x := by
    have h₂ := spinCorrelation_site hS D hc hk β hv t x
    have h₃ := spinCorrelation_site hS D hk hk β hw₀ t x
    refine h₂.symm.trans (Eq.trans ?_ (congrArg (r^2*·) h₃))
    rw [hvw]
    exact siteCorrelation_smul hS D hk _ r w t x
  have hr := pow_ne_zero 2 hr₀.ne'
  simp only [Charge.variance_congr _ _ hr hcorr,Charge.doubling_congr _ _ hr hcorr]
  exact h

/-- **The profile at every momentum.** For a flow whose time factor is not zero, the variance of the
integrated current at the time `N³` and at the momentum `p/N²` is `2N⁴ ℓ² Γ(ℓp)` up to a relative
error that is a power of `N`, uniformly in `|p| ≤ πN²`. Here `Γ` is the profile of the trace state on
the fundamental chain and `ℓ` is the scale `flowScale`. The variance times half the square of the
momentum factor is the change of the correlation function. -/
theorem uniform_profile [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) {m : ℕ} [NeZero m]
    {c : Flows} (hc : Periodic.width c + 1 ≤ m) {β : ℝ} (hJ : flowTime hS D c β ≠ 0)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |p| ≤ Real.pi*N^2 →
      |(siteCharges hS D hc β hv).spectrum.symm.variance (p/N^2) (N^3)/(2*N^4) -
        flowScale hS D c β^2*Γ (flowScale hS D c β*p)| ≤ K*N^(-η) :=
  (site_uniform hS D hd₂ hΓ hq hq₀ hqt hc hJ hv).1

/-- **The doubling defect at every momentum.** On the scale of the variance, twice the asymmetry at
the time `N³/2` and the asymmetry at the time `N³` differ by a power of `N`, uniformly in the
momentum. -/
theorem uniform_doubling [NeZero (d-1)] (hd₂ : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}
    (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0) (hqt : trace q = 0) {m : ℕ} [NeZero m]
    {c : Flows} (hc : Periodic.width c + 1 ≤ m) {β : ℝ} (hJ : flowTime hS D c β ≠ 0)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |p| ≤ Real.pi*N^2 →
      |(siteCharges hS D hc β hv).spectrum.symm.doubling (p/N^2) (N^3)/(2*N^4)| ≤ K*N^(-η) :=
  (site_uniform hS D hd₂ hΓ hq hq₀ hqt hc hJ hv).2

end Kpz.ThermalPressure.Kernel
