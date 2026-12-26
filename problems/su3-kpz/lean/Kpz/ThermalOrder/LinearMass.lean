import Kpz.ThermalOrder.LinearVector
import Kpz.ThermalOrder.Suppression
import Kpz.ThermalOrder.Response

/-!
# At most diffusive transport of a charge

If the weighted currents of a charge are time derivatives up to the error of a cutoff, the weight of the current at low frequencies is at most linear in the frequency and the wave number. The response of
the current is then bounded, and the second moment grows at most linearly.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Setting Kpz.LaxFamily Kpz.Lax Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalCurrent Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

/-- A weight at low frequencies that is at most linear in the frequency gives a bounded current response. -/
theorem response_bounded (X : Spectrum) {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : ℝ, 0 < v → v ≤ 1 → X.currentMass 0 v ≤ C*v) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 1 ≤ T → X.diffusivity T ≤ K := by
  obtain ⟨M,hM,hm⟩ := X.currentBound
  let K := 12*C+3*M
  have hK : 0 ≤ K := by positivity
  have base (T : ℝ) (h₁ : 1 ≤ T) (h₂ : T ≤ 3) : X.diffusivity T ≤ K := by
    have hT : 0 < T := by linarith
    calc X.diffusivity T ≤ ∫ _ω, T ∂X.I 0 := integral_mono (X.diffusivity_integrable hT) (integrable_const _) fun ω => div_le_self hT.le (by nlinarith [mul_nonneg (sq_nonneg T) (sq_nonneg ω)])
      _ = (X.I 0).real Set.univ*T := by rw [integral_const,smul_eq_mul]
      _ ≤ M*3 := mul_le_mul (hm 0) h₂ hT.le hM.le
      _ ≤ K := by simp only [K]; linarith
  have half (T : ℝ) (h₁ : 3 ≤ T) : X.diffusivity T ≤ 3/4*X.diffusivity (T/2)+3*C := by
    have hT : 0 < T := by linarith
    let w := 3/T
    have hw : 0 < w := by positivity
    have hw₁ : w ≤ 1 := (div_le_one hT).mpr h₁
    have hTw : T*w = 3 := by simp only [w]; field_simp
    have hi := ((integrable_const (1:ℝ) (μ:=X.I 0)).indicator (measurableSet_Icc (a:=-w) (b:=w))).const_mul T
    calc X.diffusivity T ≤ ∫ ω, (T*(Set.Icc (-w) w).indicator (fun _ => (1:ℝ)) ω+3/4*(T/2/(1+(T/2)^2*ω^2))) ∂X.I 0 := by
          refine integral_mono (X.diffusivity_integrable hT) (hi.add ((X.diffusivity_integrable (by positivity : 0 < T/2)).const_mul _)) fun ω => ?_
          by_cases hω : ω ∈ Set.Icc (-w) w
          · simp only [Set.indicator_of_mem hω,mul_one]
            have k₁ : T/(1+T^2*ω^2) ≤ T := div_le_self hT.le (by nlinarith [mul_nonneg (sq_nonneg T) (sq_nonneg ω)])
            have k₂ : 0 ≤ 3/4*(T/2/(1+(T/2)^2*ω^2)) := by positivity
            linarith
          · simp only [Set.indicator_of_notMem hω,mul_zero,zero_add]
            have k₁ := mul_le_mul_of_nonneg_left (Spectrum.outside hw hω) (sq_nonneg T)
            have k₂ : T^2*w^2 = 9 := by rw [← mul_pow,hTw]; norm_num
            rw [k₂] at k₁
            rw [div_div,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      _ = T*X.currentMass 0 w+3/4*X.diffusivity (T/2) := by
          rw [integral_add hi ((X.diffusivity_integrable (by positivity : 0 < T/2)).const_mul _),integral_const_mul,integral_const_mul,integral_indicator_const _ measurableSet_Icc,smul_eq_mul,mul_one]
          rfl
      _ ≤ T*(C*w)+3/4*X.diffusivity (T/2) := by gcongr; exact h w hw hw₁
      _ = _ := by rw [show T*(C*w) = C*(T*w) by ring,hTw]; ring
  have all (j : ℕ) : ∀ T : ℝ, 1 ≤ T → T ≤ 3*2^j → X.diffusivity T ≤ K := by
    induction j with
    | zero => exact fun T h₁ h₂ => base T h₁ (by simpa using h₂)
    | succ j ih =>
      intro T h₁ h₂
      rcases le_or_gt T 3 with h₃ | h₃
      · exact base T h₁ h₃
      · have h₄ := ih (T/2) (by linarith) (by rw [pow_succ] at h₂; linarith)
        have h₅ := half T h₃.le
        simp only [K] at h₄ ⊢
        linarith
  refine ⟨K,hK,fun T hT => ?_⟩
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt T (show (1:ℝ) < 2 by norm_num)
  exact all j T hT (by linarith [show (0:ℝ) ≤ 2^j by positivity])

/-- The variance of the integrated current then grows at most linearly. -/
theorem variance_linear (X : Spectrum) {K : ℝ} (h : ∀ T : ℝ, 1 ≤ T → X.diffusivity T ≤ K) (t : ℝ) : X.variance 0 t ≤ 8*K*(1+|t|) := by
  have h₀ : 0 ≤ |t| := abs_nonneg t
  have h₁ : X.variance 0 t = X.variance 0 |t| := by
    unfold Spectrum.variance
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    rcases abs_cases t with ⟨e,-⟩ | ⟨e,-⟩
    · rw [e]
    · rw [e]
      rcases eq_or_ne ω 0 with hω | hω
      · rw [hω,fejer_zero,fejer_zero,neg_sq]
      · rw [fejer_of_ne hω,fejer_of_ne hω,mul_neg,Real.cos_neg]
  rw [h₁]
  calc _ ≤ 8*(1+|t|)*X.diffusivity (1+|t|) := X.variance_response h₀ (by linarith) (by linarith)
    _ ≤ 8*(1+|t|)*K := mul_le_mul_of_nonneg_left (h _ (by linarith)) (by positivity)
    _ = _ := by ring

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ q : One d}

/-- The range of the operator and the length of the block that belong to the frequency `v` and to `u`, the sum of the frequency and the wave number. -/
theorem linear_scales {S v u : ℝ} {R₁ r₀ : ℕ} (hS : 1 ≤ S) (hv : 0 < v) (hv₁ : v ≤ 1) (hs : v*(8*(R₁:ℝ)^3+r₀+8) ≤ 1) (hR₁ : 103680*S^4 ≤ R₁) (hvu : v ≤ u) (hu₃ : u^3 ≤ 8*v^2) :
    u ≤ 1 ∧ ∃ R r : ℕ, R₁ ≤ R ∧ 1 ≤ R*u ∧ R*u ≤ 2 ∧ r₀+8 ≤ r ∧ 2*S ≤ r*v ∧ R ≤ r ∧ edges (r^4+4*r+4) ≤ R^7 := by
  have q₁ : 0 ≤ v*(8*(R₁:ℝ)^3) := by positivity
  have q₂ : 0 ≤ v*(r₀:ℝ) := by positivity
  have hv₈ : 8*v ≤ 1 := by linarith
  have hvr : v*(r₀+8) ≤ 1 := by linarith
  have hvR₁ : 8*(R₁:ℝ)^3*v^2 ≤ 1 := by
    calc _ = v*(v*(8*(R₁:ℝ)^3)) := by ring
      _ ≤ 1*1 := mul_le_mul hv₁ (by linarith) q₁ zero_le_one
      _ = 1 := one_mul 1
  have hu : 0 < u := hv.trans_le hvu
  have hu₁ : u ≤ 1 := by
    by_contra hcon
    have h₁ : 1 < u^3 := one_lt_pow₀ (not_le.mp hcon) (by norm_num)
    nlinarith
  let R := ⌈u⁻¹⌉₊
  have hR₂ : u⁻¹ ≤ R := Nat.le_ceil _
  have hu₂ : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr hu₁
  have hR₃ : (R:ℝ) ≤ 2*u⁻¹ := by linarith [Nat.ceil_lt_add_one (inv_nonneg.mpr hu.le)]
  have hR₄ : (0:ℝ) < R := by linarith
  have hRu : 1 ≤ R*u := by
    calc (1:ℝ) = u⁻¹*u := (inv_mul_cancel₀ hu.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hR₂ hu.le
  have hRu' : R*u ≤ 2 := by
    calc _ ≤ 2*u⁻¹*u := mul_le_mul_of_nonneg_right hR₃ hu.le
      _ = 2 := by field_simp
  have hRc : 1 ≤ (R:ℝ)^3*(8*v^2) := by
    calc 1 ≤ (R*u)^3 := one_le_pow₀ hRu
      _ = (R:ℝ)^3*u^3 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hu₃ (by positivity)
  have hR₅ : R₁ ≤ R := by
    have h₁ : (R₁:ℝ)^3 ≤ (R:ℝ)^3 := by
      refine le_of_mul_le_mul_right ?_ (show 0 < 8*v^2 by positivity)
      calc _ = 8*(R₁:ℝ)^3*v^2 := by ring
        _ ≤ 1 := hvR₁
        _ ≤ _ := hRc
    exact_mod_cast le_of_pow_le_pow_left₀ (by norm_num) hR₄.le h₁
  let r := ⌈2*S/v⌉₊
  have hS₀ : 0 < S := by linarith
  have hr₁ : 2*S/v ≤ r := Nat.le_ceil _
  have hvinv : 1 ≤ S/v := (one_le_div hv).mpr (by linarith)
  have hr₂ : (r:ℝ) ≤ 3*S/v := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2*S/v by positivity)
    have e : 3*S/v = 2*S/v+S/v := by ring
    linarith
  have hvr₂ : 2*S ≤ r*v := (div_le_iff₀ hv).mp hr₁
  have hvr₃ : r*v ≤ 3*S := (le_div_iff₀ hv).mp hr₂
  have hr₃ : r₀+8 ≤ r := by
    have h₁ : ((r₀+8:ℕ):ℝ)*v ≤ r*v := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_right h₁ hv
  have hRr : R ≤ r := by
    have h₁ : (R:ℝ)*v ≤ r*v := by
      calc _ ≤ R*u := mul_le_mul_of_nonneg_left hvu hR₄.le
        _ ≤ 2 := hRu'
        _ ≤ _ := by linarith
    exact_mod_cast le_of_mul_le_mul_right h₁ hv
  refine ⟨hu₁,R,r,hR₅,hRu,hRu',hr₃,hvr₂,hRr,?_⟩
  have hrr : r ≤ r^4 := Nat.le_self_pow (by norm_num) r
  have h₁ : edges (r^4+4*r+4) ≤ 20*r^4 := by unfold edges; omega
  have h₂ : 1 ≤ 64*(R:ℝ)^6*v^4 := by
    calc 1 ≤ ((R:ℝ)^3*(8*v^2))^2 := one_le_pow₀ hRc
      _ = _ := by ring
  have h₃ : 103680*S^4 ≤ R := hR₁.trans (by exact_mod_cast hR₅)
  have h₄ : 20*(r:ℝ)^4 ≤ (R:ℝ)^7 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < v^4 by positivity)
    calc 20*(r:ℝ)^4*v^4 = 20*(r*v)^4 := by ring
      _ ≤ 20*(3*S)^4 := by gcongr
      _ = 103680*S^4/64*1 := by ring
      _ ≤ R/64*(64*(R:ℝ)^6*v^4) := by gcongr
      _ = _ := by ring
  exact h₁.trans (by exact_mod_cast h₄)

/-- The plane waves of the current on the central block of `r^4` sites. Here `s^2` is the sum of the frequency and the wave number. -/
theorem linear_wave {B s κ : ℝ} {R r : ℕ} (hB : 0 < B) (hs : 0 < s) (hr : 0 < r) (hRr : R ≤ r) (hκ : |κ| ≤ s^2) (hRu : 1 ≤ R*s^2) (hRu' : R*s^2 ≤ 2) (hN : 2 ≤ s^2*r)
    (h : ∀ F : ℤ → ℂ, (∀ x, F x ≠ 0 → 4*(R:ℤ) ≤ x ∧ x+4*R ≤ (edges (r^4+4*r+4):ℕ)) → ∃ W : Obs d (edges (r^4+4*r+4)+1),
      deviation (fieldEnergy η β ψ (edges (r^4+4*r+4))) 1 (dot (η.HZ 0 (edges (r^4+4*r+4)+1)) W-∑ x ∈ box (edges (r^4+4*r+4)), F x•placeAt (η.jcur2 q) (edges (r^4+4*r+4)) x) ≤
        B*(√(R:ℝ)*√(∑ x ∈ box (edges (r^4+4*r+4)), ‖F x-F (x-1)‖^2)+√(∑ x ∈ box (edges (r^4+4*r+4)), ‖F x‖^2)/√(R:ℝ)) ∧
      deviation (fieldEnergy η β ψ (edges (r^4+4*r+4))) 1 W ≤ B*(√(R:ℝ)*√(∑ x ∈ box (edges (r^4+4*r+4)), ‖F x‖^2))) :
    ∃ W : Obs d (edges (r^4+4*r+4)+1),
      deviation (fieldEnergy η β ψ (edges (r^4+4*r+4))) 1 (dot (η.HZ 0 (edges (r^4+4*r+4)+1)) W-∑ x ∈ box (edges (r^4+4*r+4)), waveWeight κ (r^4+4*r+4+1) (r^4) x•placeAt (η.jcur2 q) (edges (r^4+4*r+4)) x) ≤ 5*B*s*√(r^4:ℕ) ∧
      deviation (fieldEnergy η β ψ (edges (r^4+4*r+4))) 1 W ≤ 2*B/s*√(r^4:ℕ) := by
  have hrr : r ≤ r^4 := Nat.le_self_pow (by norm_num) r
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨W,a₁,a₂⟩ := h (waveWeight κ (r^4+4*r+4+1) (r^4)) fun x hx => by
    have k₁ := waveWeight_support hx
    unfold edges
    omega
  generalize edges (r^4+4*r+4) = M at *
  let N := √((r^4:ℕ):ℝ)
  have hN₀ : 0 ≤ N := Real.sqrt_nonneg _
  have hN₁ : N = (r:ℝ)^2 := by simp only [N]; rw [show ((r^4:ℕ):ℝ) = ((r:ℝ)^2)^2 by push_cast; ring,Real.sqrt_sq (by positivity)]
  have hN₂ : 2 ≤ s^2*N := by
    rw [hN₁]
    calc (2:ℝ) ≤ s^2*r*1 := by linarith
      _ ≤ s^2*r*r := mul_le_mul_of_nonneg_left hr₁ (by positivity)
      _ = _ := by ring
  have z₁ : √(R:ℝ) ≤ 2/s := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by positivity)]
    linarith
  have z₂ : 1/s ≤ √(R:ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith
  have t₁ : √(∑ x ∈ box M, ‖waveWeight κ (r^4+4*r+4+1) (r^4) x‖^2) ≤ N := Real.sqrt_le_sqrt (waveWeight_total _ _ _ _)
  have t₂ : √(∑ x ∈ box M, ‖waveWeight κ (r^4+4*r+4+1) (r^4) x-waveWeight κ (r^4+4*r+4+1) (r^4) (x-1)‖^2) ≤ |κ| *N+2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,(waveWeight_change _ _ _ _).trans ?_⟩
    have k₁ : N^2 = ((r^4:ℕ):ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have k₂ : 0 ≤ |κ| *N := by positivity
    rw [← k₁,← sq_abs κ]
    nlinarith
  have t₃ : |κ| *N+2 ≤ s^2*N+s^2*N := add_le_add (mul_le_mul_of_nonneg_right hκ hN₀) hN₂
  refine ⟨W,a₁.trans ?_,a₂.trans ?_⟩
  · calc _ ≤ B*(2/s*(s^2*N+s^2*N)+N/(1/s)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hB.le
          · exact mul_le_mul z₁ (t₂.trans t₃) (Real.sqrt_nonneg _) (by positivity)
          · exact div_le_div₀ hN₀ t₁ (by positivity) z₂
      _ = 5*B*s*N := by field_simp; ring
  · calc _ ≤ B*(2/s*N) := mul_le_mul_of_nonneg_left (mul_le_mul z₁ t₁ (Real.sqrt_nonneg _) (by positivity)) hB.le
      _ = 2*B/s*N := by ring

/-- **A linear bound for the weight at low frequencies**, uniform in the wave number. -/
theorem NearDerivative.mass (h : NearDerivative η β ψ q) (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k v : ℝ, 0 < v → v ≤ 1 → (G.charge q hc hp).spectrum.symm.currentMass k v ≤ C*(v+Dk k) := by
  obtain ⟨S,E,hS,hE,hsig⟩ := chain_signal G hc hp hq
  obtain ⟨B,hB,hw⟩ := h
  let X := (G.charge q hc hp).spectrum.symm
  obtain ⟨M,hM,hm⟩ := X.currentBound
  obtain ⟨Y,hY⟩ := X.spinBound
  have hY₀ : 0 ≤ Y := measureReal_nonneg.trans (hY 0)
  have hπ := Real.pi_pos
  let χ := G.susceptibility q
  have hχ : 0 < χ := hp
  have hχ' : 0 < √χ := Real.sqrt_pos.mpr hχ
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp (hsig 4 le_rfl)
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (hw 7)
  let R₁ := R₀+⌈103680*S^4⌉₊+1
  let v₀ := (8*(R₁:ℝ)^3+r₀+8)⁻¹
  have hv₀ : 0 < v₀ := by positivity
  let C₁ := 26*B/√χ+8*E
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨M/v₀+Y*(Real.pi/2)^3+C₁^2*(Real.pi/2),by positivity,fun k v hv hv₁ => ?_⟩
  have hDk : 0 ≤ Dk k := by unfold Dk; positivity
  have p₁ : 0 ≤ M/v₀*(v+Dk k) := by positivity
  have p₂ : 0 ≤ Y*(Real.pi/2)^3*(v+Dk k) := by positivity
  have p₃ : 0 ≤ C₁^2*(Real.pi/2)*(v+Dk k) := by positivity
  rw [add_mul,add_mul]
  rcases lt_or_ge v₀ v with hs | hs
  · have h₁ : M ≤ M/v₀*(v+Dk k) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hv₀]
      exact mul_le_mul_of_nonneg_left (by linarith) hM.le
    have h₂ : X.currentMass k v ≤ M := (measureReal_mono (Set.subset_univ _)).trans (hm k)
    linarith
  obtain ⟨k',hk',hD,hph⟩ := reduce_wave k
  have hJ : 2/Real.pi*|k'| ≤ Dk k := by rw [hD]; exact Kpz.Transport.Dk_ge_abs_jordan hk'
  have hJ' : |k'| ≤ Real.pi/2*Dk k := by
    calc |k'| = Real.pi/2*(2/Real.pi*|k'|) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ (by positivity)
  have hk₀ := abs_nonneg k'
  rcases lt_or_ge (v^2) (|k'|^3) with hkv | hkv
  · have h₁ : 0 < |k'| := by
      by_contra hcon
      have : |k'| = 0 := le_antisymm (not_lt.mp hcon) hk₀
      rw [this] at hkv
      nlinarith [sq_nonneg v]
    have h₂ : 0 < Dk k := lt_of_lt_of_le (by positivity) hJ
    have h₃ := (mass_continuity X k hv.le).trans (mul_le_mul_of_nonneg_left (hY k) (sq_nonneg v))
    have h₄ : |k'|^3 ≤ (Real.pi/2*Dk k)^3 := pow_le_pow_left₀ hk₀ hJ' 3
    have h₅ : X.currentMass k v ≤ Y*(Real.pi/2)^3*Dk k := by
      refine le_of_mul_le_mul_left (h₃.trans ?_) (show 0 < Dk k^2 by positivity)
      calc v^2*Y ≤ (Real.pi/2*Dk k)^3*Y := mul_le_mul_of_nonneg_right (hkv.le.trans h₄) hY₀
        _ = _ := by ring
    have h₆ : Y*(Real.pi/2)^3*Dk k ≤ Y*(Real.pi/2)^3*(v+Dk k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hden : 0 < 8*(R₁:ℝ)^3+r₀+8 := by positivity
  have hvR : v*(8*(R₁:ℝ)^3+r₀+8) ≤ 1 := by
    calc _ ≤ v₀*(8*(R₁:ℝ)^3+r₀+8) := mul_le_mul_of_nonneg_right hs hden.le
      _ = 1 := inv_mul_cancel₀ hden.ne'
  let u := v+|k'|
  have hu : 0 < u := by positivity
  have hvu : v ≤ u := le_add_of_nonneg_right hk₀
  have hu₃ : u^3 ≤ 8*v^2 := by
    have h₁ : v^3 ≤ v^2 := pow_le_pow_of_le_one hv.le hv₁ (by norm_num)
    have h₂ : u^3 ≤ 4*(v^3+|k'|^3) := by
      simp only [u]
      nlinarith [mul_nonneg (add_nonneg hv.le hk₀) (sq_nonneg (v-|k'|))]
    linarith
  have hR₁ : 103680*S^4 ≤ R₁ := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈103680*S^4⌉₊ ≤ R₁))
  obtain ⟨hu₁,R,r,c₁,c₂,c₃,c₄,c₅,c₆,c₇⟩ := linear_scales hS hv hv₁ hvR hR₁ hvu hu₃
  let s := √u
  have hs₀ : 0 < s := Real.sqrt_pos.mpr hu
  have hs₂ : s^2 = u := Real.sq_sqrt hu.le
  have hs₁ : s ≤ 1 := Real.sqrt_le_one.mpr hu₁
  have hr₁ : 0 < r := by omega
  have hsv : 2 ≤ s^2*r := by
    rw [hs₂]
    calc (2:ℝ) ≤ r*v := by linarith
      _ ≤ r*u := mul_le_mul_of_nonneg_left hvu (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  have hSr : S*(2*v)⁻¹ ≤ r := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have hmass := block_mass G hc hp hq (n:=r^4+4*r+4) hr₁ (by omega) (k':=k') (ζ:=5*B*s) (ξ:=2*B/s) (by positivity) (by positivity) hE.le hv hph
    (hr₀ r (by omega) _ le_rfl k (2*v)⁻¹ (by positivity) hSr) fun κ hκ =>
      linear_wave hB hs₀ hr₁ c₆ (by rw [hκ,hs₂]; exact le_add_of_nonneg_left hv.le) (by rw [hs₂]; exact c₂) (by rw [hs₂]; exact c₃) hsv fun F hF => hR₀ R (by omega) _ F c₇ hF
  have hfin : 2*(5*B*s/√χ+(2*(2*B/s/√χ)+2*E)/(2*v)⁻¹) ≤ C₁*s := by
    have k₁ : v/s ≤ s := by rw [div_le_iff₀ hs₀,← sq,hs₂]; exact hvu
    have k₂ : v ≤ s := by
      calc v ≤ u := hvu
        _ = s*s := by rw [← sq,hs₂]
        _ ≤ s*1 := mul_le_mul_of_nonneg_left hs₁ hs₀.le
        _ = s := mul_one s
    calc _ = 10*B/√χ*s+16*B/√χ*(v/s)+8*E*v := by rw [div_inv_eq_mul]; field_simp; ring
      _ ≤ 10*B/√χ*s+16*B/√χ*s+8*E*s := by gcongr
      _ = _ := by simp only [C₁]; ring
  have hlast : X.currentMass k v ≤ C₁^2*(Real.pi/2)*(v+Dk k) := by
    refine hmass.trans ((pow_le_pow_left₀ (by positivity) hfin 2).trans ?_)
    rw [mul_pow,hs₂,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have k₁ : 1 ≤ Real.pi/2 := by linarith [Real.pi_gt_three]
    simp only [u]
    nlinarith
  linarith

end Kpz.ThermalOrder
