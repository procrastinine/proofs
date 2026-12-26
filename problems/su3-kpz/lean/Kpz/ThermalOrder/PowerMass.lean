import Kpz.ThermalOrder.Waves

/-!
# A power bound for the low-frequency weight

The weight of the current in the frequencies up to `v` is at most a constant times a power of `v`, uniformly in the wave number. For small wave numbers this follows from approximate primitives in blocks
of about `v^(-1/2)` sites, and for larger wave numbers from the continuity equation.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.CurrentBound Kpz.ThermalCurrent
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

/-- The logarithm of the length of the chain is smaller than any power of the length of the blocks. -/
theorem onset_bound {H₁ : ℝ} (hH : 1 ≤ H₁) {s n k : ℕ} (hs : 2 ≤ s) (hn : n ≤ s^k) : onset H₁ n ≤ H₁*(128*(k+2)+1)^32*√s := by
  have hs₂ : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0:ℝ) < s := by linarith
  have hs₁ : (1:ℝ) ≤ s := by linarith
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h₁ : (n:ℝ)+3 ≤ (s:ℝ)^(k+2) := by
    have h₂ : (n:ℝ) ≤ (s:ℝ)^k := by exact_mod_cast hn
    have h₃ : (1:ℝ) ≤ (s:ℝ)^k := one_le_pow₀ hs₁
    have h₄ : (4:ℝ) ≤ (s:ℝ)^2 := by nlinarith
    calc _ ≤ 4*(s:ℝ)^k := by linarith
      _ ≤ (s:ℝ)^2*(s:ℝ)^k := by gcongr
      _ = _ := by ring
  have h₂ : Real.log ((n:ℝ)+3) ≤ (k+2)*Real.log s := by
    have := Real.log_le_log (by positivity) h₁
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have h₃ := Real.log_le_rpow_div hs₀.le (show (0:ℝ) < 1/128 by norm_num)
  have h₄ : 1 ≤ (s:ℝ)^(1/128:ℝ) := Real.one_le_rpow hs₁ (by norm_num)
  have h₀ : 0 ≤ Real.log ((n:ℝ)+3) := Real.log_nonneg (by have : (0:ℝ) ≤ n := Nat.cast_nonneg _
                                                          linarith)
  have h₅ : 1+Real.log ((n:ℝ)+3) ≤ (128*(k+2)+1)*(s:ℝ)^(1/128:ℝ) := by
    rw [div_eq_mul_inv,show ((1:ℝ)/128)⁻¹ = 128 by norm_num] at h₃
    have := mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ k+2 by positivity)
    linarith
  have h₆ : ((s:ℝ)^(1/128:ℝ))^32 ≤ √s := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hs₀.le,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num)
  unfold onset
  calc _ ≤ H₁*((128*(k+2)+1)*(s:ℝ)^(1/128:ℝ))^32 := by gcongr
    _ = H₁*(128*(k+2)+1)^32*((s:ℝ)^(1/128:ℝ))^32 := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-- The error in terms of the length of the blocks only. -/
theorem loss_power {K₀ δ H₁ : ℝ} (hK : 0 ≤ K₀) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hH : 1 ≤ H₁) {s n k : ℕ} (hs : 2 ≤ s) (hn : n ≤ s^k) : loss K₀ (onset H₁ n) δ s ≤ K₀*(H₁*(128*(k+2)+1)^32)*(s:ℝ)^(-(δ/2)) := by
  have hs₀ : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h₁ : 1 ≤ H₁*(128*((k:ℝ)+2)+1)^32 := one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ (by linarith [show (0:ℝ) ≤ k from Nat.cast_nonneg k]))
  have h₂ : onset H₁ n/s ≤ H₁*(128*(k+2)+1)^32*(s:ℝ)^(-(1/2):ℝ) := by
    rw [div_le_iff₀ hs₀,mul_assoc,← Real.rpow_add_one hs₀.ne']
    refine (onset_bound hH hs hn).trans_eq ?_
    rw [Real.sqrt_eq_rpow]
    norm_num
  have h₃ : 0 ≤ onset H₁ n/s := div_nonneg (by linarith [onset_ge hH n]) hs₀.le
  unfold loss
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  calc _ ≤ (H₁*(128*(k+2)+1)^32*(s:ℝ)^(-(1/2):ℝ))^δ := Real.rpow_le_rpow h₃ h₂ hδ
    _ = (H₁*(128*(k+2)+1)^32)^δ*(s:ℝ)^(-(δ/2)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hs₀.le]
      congr 2
      ring
    _ ≤ (H₁*(128*(k+2)+1)^32)^(1:ℝ)*(s:ℝ)^(-(δ/2)) := by gcongr
    _ = _ := by rw [Real.rpow_one]

/-- The operator norms do not matter for long blocks. -/
theorem norms_small {d : ℕ} [NeZero d] (η : Bond d) {b C κ : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hκ : 0 < κ) (k : ℕ) : ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, n ≤ s^k → (s:ℝ)^k*(C*Real.exp (-(κ*s))*fillNorm η b n (growth s) s^2) ≤ 1 := by
  let c := 2*(1+‖η.h‖)+b
  have hc : 0 ≤ c := by positivity
  have ht : Tendsto (fun s : ℕ => (s:ℝ)^(1/8:ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (exponential_dominates (C*c^2) 2 hκ (24*k+16) (show 1 < 8 by norm_num) (by norm_num)),ht.eventually (eventually_ge_atTop 1)] with s h₁ h₂ n hn
  have hs₀ : (0:ℝ) ≤ s := Nat.cast_nonneg _
  let t := (s:ℝ)^(1/8:ℝ)
  have hts : (s:ℝ) = t^8 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hs₀]
    norm_num
  change C*c^2*t^(24*k+16)*Real.exp (2*t^1) ≤ Real.exp (κ*t^8) at h₁
  change 1 ≤ t at h₂
  have ht₀ : 0 < t := by linarith
  have hup (k : ℕ) : 1 ≤ t^k := one_le_pow₀ h₂
  have hn' : (n:ℝ) ≤ t^(8*k) := by
    have : (n:ℝ) ≤ (s:ℝ)^k := by exact_mod_cast hn
    rwa [hts,← pow_mul] at this
  have hη := norm_nonneg η.h
  have hE : 1 ≤ Real.exp t := Real.one_le_exp ht₀.le
  have hk : t^(8*k) ≤ t^(8*k+8) := pow_le_pow_right₀ h₂ (by omega)
  have h₃ : fillNorm η b n (growth s) s ≤ c*t^(8*k+8)*Real.exp t := by
    have a₁ : 1+n*‖η.h‖ ≤ (1+‖η.h‖)*t^(8*k+8) := by nlinarith [hup (8*k+8),mul_le_mul_of_nonneg_right (hn'.trans hk) hη]
    have a₂ : s*b ≤ b*t^(8*k+8)*Real.exp t := by
      calc _ ≤ t^(8*k+8)*b := by rw [hts]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₂ (by omega)) hb
        _ ≤ t^(8*k+8)*b*Real.exp t := le_mul_of_one_le_right (by positivity) hE
        _ = _ := by ring
    unfold fillNorm growth
    calc _ ≤ 2*((1+‖η.h‖)*t^(8*k+8))*Real.exp t+b*t^(8*k+8)*Real.exp t := by gcongr
      _ = _ := by simp only [c]; ring
  have h₄ : 0 ≤ fillNorm η b n (growth s) s := by
    have := growth_nonneg s
    unfold fillNorm
    positivity
  calc _ ≤ (s:ℝ)^k*(C*Real.exp (-(κ*s))*(c*t^(8*k+8)*Real.exp t)^2) := by gcongr
    _ = C*c^2*t^(24*k+16)*Real.exp (2*t^1)*Real.exp (-(κ*t^8)) := by
      rw [show Real.exp (2*t^1) = Real.exp t^2 by rw [← Real.exp_nat_mul]; norm_num,hts]
      ring
    _ ≤ Real.exp (κ*t^8)*Real.exp (-(κ*t^8)) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

/-- A power bound for the weight of the current at low frequencies, uniform in the wave number. -/
def Suppressed (X : Spectrum) (δ : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ k v : ℝ, 0 < v → v ≤ 1 → X.currentMass k v ≤ C*v^δ

/-- The continuity equation bounds the weight at larger wave numbers. -/
theorem mass_continuity (X : Spectrum) (k : ℝ) {v : ℝ} (hv : 0 ≤ v) : Dk k^2*X.currentMass k v ≤ v^2*(X.S k).real Set.univ := by
  have hs : MeasurableSet (Set.Icc (-v) v) := measurableSet_Icc
  have h₁ := congrArg (fun μ : Measure ℝ => μ (Set.Icc (-v) v)) (X.ward k)
  simp only [Measure.smul_apply,smul_eq_mul] at h₁
  rw [withDensity_apply _ hs] at h₁
  have h₂ : ∫⁻ ω in Set.Icc (-v) v, ENNReal.ofReal (ω^2) ∂X.S k ≤ ENNReal.ofReal (v^2)*(X.S k) Set.univ := by
    calc _ ≤ ∫⁻ _ω in Set.Icc (-v) v, ENNReal.ofReal (v^2) ∂X.S k := by
          refine setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal ?_
          exact sq_le_sq' hω.1 hω.2
      _ = ENNReal.ofReal (v^2)*(X.S k) (Set.Icc (-v) v) := by rw [setLIntegral_const]
      _ ≤ _ := by gcongr; exact Set.subset_univ _
  rw [h₁] at h₂
  have h₃ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h₂
  rwa [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at h₃

/-- It suffices to consider small frequencies and wave numbers that are not much larger. -/
theorem suppressed_of_small {X : Spectrum} {δ v₀ C : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hv₀ : 0 < v₀) (hC : 0 ≤ C) (h : ∀ k k' v : ℝ, (∀ x : ℤ, ph k x = ph k' x) → 0 < v → v ≤ v₀ → v ≤ 1 → |k'| ≤ v^(3/4:ℝ) → X.currentMass k v ≤ C*v^δ) : Suppressed X δ := by
  obtain ⟨M,hM,hm⟩ := X.currentBound
  obtain ⟨B,hB⟩ := X.spinBound
  have hB₀ : 0 ≤ B := measureReal_nonneg.trans (hB 0)
  refine ⟨C+B*(Real.pi/2)^2+M/v₀^δ,by positivity,fun k v hv hv₁ => ?_⟩
  have hvδ : 0 < v^δ := Real.rpow_pos_of_pos hv δ
  have p₁ : 0 ≤ C*v^δ := by positivity
  have p₂ : 0 ≤ B*(Real.pi/2)^2*v^δ := by positivity
  have p₃ : 0 ≤ M/v₀^δ*v^δ := by positivity
  rw [add_mul,add_mul]
  rcases le_or_gt v v₀ with hs | hs
  · obtain ⟨k',hk',hD,hph⟩ := reduce_wave k
    rcases le_or_gt |k'| (v^(3/4:ℝ)) with hk | hk
    · linarith [h k k' v hph hv hs hv₁ hk]
    · have h₁ := Kpz.Transport.Dk_ge_abs_jordan hk'
      rw [← hD] at h₁
      have hw : 0 < v^(3/4:ℝ) := Real.rpow_pos_of_pos hv _
      have h₂ : 2/Real.pi*v^(3/4:ℝ) ≤ Dk k := (mul_le_mul_of_nonneg_left hk.le (by positivity)).trans h₁
      have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
      have h₄ := (mass_continuity X k hv.le).trans (mul_le_mul_of_nonneg_left (hB k) (sq_nonneg v))
      have h₅ := (mul_le_mul_of_nonneg_right h₃ (X.currentMass_nonneg k v)).trans h₄
      have h₆ : (v^(3/4:ℝ))^2*v^(1/2:ℝ) = v^2 := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hv.le,← Real.rpow_add hv,← Real.rpow_natCast]
        norm_num
      have h₇ : X.currentMass k v ≤ B*(Real.pi/2)^2*v^(1/2:ℝ) := by
        refine le_of_mul_le_mul_left (h₅.trans_eq ?_) (show 0 < (2/Real.pi*v^(3/4:ℝ))^2 by positivity)
        rw [← h₆]
        field_simp
      have h₈ : v^(1/2:ℝ) ≤ v^δ := Real.rpow_le_rpow_of_exponent_ge hv hv₁ hδ'
      have h₉ := mul_le_mul_of_nonneg_left h₈ (show 0 ≤ B*(Real.pi/2)^2 by positivity)
      linarith
  · have h₁ : M ≤ M/v₀^δ*v^δ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv₀.le hs.le hδ) hM.le
    have h₂ : X.currentMass k v ≤ M := (measureReal_mono (Set.subset_univ _)).trans (hm k)
    linarith

end Kpz.ThermalOrder
