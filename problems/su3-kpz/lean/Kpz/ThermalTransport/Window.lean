import Kpz.ThermalTransport.Physical

/-!
# Fourier testing on a fixed interval

For a fixed test of length R, modulation aligns all R translates at
the tested momentum. On a wave of length W the two end effects are
bounded by a constant times W to the power minus one half. Consequently
it suffices that the correlations of the test itself are summable.
No summability of the unsmoothed correlations is required.
-/

noncomputable section

open Filter Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H)

private theorem wave_split (v : H) (k : ℝ) (L W : ℕ) :
    E.wave v k (L+W) = E.wave v k L + ph k L • E.T L (E.wave v k W) := by
  simp only [wave,Finset.sum_range_add,map_sum,map_smul,Finset.smul_sum,
    Nat.cast_add,ph_add,mul_smul,E.add]

private theorem wave_shift (v : H) (k : ℝ) (L W : ℕ) :
    ph k L • E.wave (E.T L v) k W - E.wave v k W =
      ph k W • E.T W (E.wave v k L) - E.wave v k L := by
  have e : E.wave (E.T L v) k W = E.T L (E.wave v k W) := by
    simp only [wave,map_sum,map_smul,E.add,add_comm]
  have h := E.wave_split v k L W
  rw [Nat.add_comm,E.wave_split] at h
  rw [e]
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using h.symm)

theorem packet_shift (v : H) (k : ℝ) (L : ℕ) :
    Tendsto (fun W => ph k L • E.packet k W (E.T L v) - E.packet k W v)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun W : ℕ => (Real.sqrt (W:ℝ))⁻¹ * (‖E.wave v k L‖ + ‖E.wave v k L‖))
      atTop (𝓝 0) := by
    simpa using ((Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop).mul_const
        (‖E.wave v k L‖ + ‖E.wave v k L‖)
  apply squeeze_zero_norm _ ht
  intro W
  rw [packet_apply,packet_apply,smul_comm (ph k L),← smul_sub,wave_shift,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) (by positivity)
  rw [norm_smul,norm_ph,one_mul,LinearIsometry.norm_map]

theorem packet_wave (v : H) (k : ℝ) (R : ℕ) :
    Tendsto (fun W => E.packet k W (E.wave v k R) - (R:ℂ) • E.packet k W v)
      atTop (𝓝 0) := by
  induction R with
  | zero => simp [wave]
  | succ R ih =>
    have h : E.wave v k (R+1) = E.wave v k R + ph k R • E.T R v := by
      rw [wave,wave,Finset.sum_range_succ]
    simpa only [h,map_add,map_smul,Nat.cast_add,Nat.cast_one,add_smul,
      one_smul,add_sub_add_comm,add_zero] using ih.add (E.packet_shift v k R)

/-- The exact test in the finite-temperature averaging argument,
including the factor one over R. -/
def window (v w : H) (k : ℝ) (R : ℕ) : ℂ :=
  (R:ℂ)⁻¹ * ∑' m, ph k m * ⟪E.wave v k R,E.T m w⟫_ℂ

theorem window_limit (v w : H) (k : ℝ) {R : ℕ} (hR : 0 < R)
    (hs : Summable (fun m => ⟪E.wave v k R,E.T m w⟫_ℂ))
    {B : ℝ} (hb : ∀ᶠ W in atTop, ‖E.packet k W w‖ ≤ B) :
    Tendsto (fun W => ⟪E.packet k W v,E.packet k W w⟫_ℂ) atTop (𝓝 (E.window v w k R)) := by
  let δ (W : ℕ) := E.packet k W (E.wave v k R) - (R:ℂ) • E.packet k W v
  have ht : Tendsto (fun W => ⟪δ W,E.packet k W w⟫_ℂ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun W => ‖δ W‖ * B) atTop (𝓝 0) by
      simpa [δ] using (E.packet_wave v k R).norm.mul_const B)
    exact hb.mono fun W h => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have h := ((E.static_limit hs k).sub ht).const_mul (R:ℂ)⁻¹
  have h₀ : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  simp only [δ,inner_sub_left,inner_smul_left,sub_sub_cancel,Complex.conj_natCast,
    inv_mul_cancel_left₀ h₀,sub_zero,phi,E.time_zero] at h
  exact h

end Kpz.ThermalTransport.Equilibrium

