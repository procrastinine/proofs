module

public import Squeezing.GraphEnergyGaussianRotorFrequency

@[expose] public section

/-!
# Gaussian spin rotation and the subsequent loss of coherence

At times comparable to the square root of volume the normalized
raising spin has a Gaussian two-time correlation. Above that scale
the correlation vanishes for as long as the integrated error from
the graph torque stays small.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology
variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b t : ℕ → ℝ} {J Jz m β c : ℝ}
variable {z τ : ℝ} {T : ℕ → ℝ}

theorem motion_of_charge (g : Diffuse P c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hm : Phase (β*J/2) m) (h₀ : 0 < m) (hb : Tendsto b atTop (𝓝 β))
    (hw : Tendsto (fun i => |t i| * rate (P i)/n i) atTop (𝓝 0))
    (ht : Tendsto (fun i => characteristic (xxz 0 J Jz (P i)) (jz (n i)) (b i)
      (t i*(J-Jz)*step (n i))) atTop (𝓝 (z:ℂ))) :
    let w := fun i => probe J Jz m (P i)
    (Tendsto (fun i => correlation (w i) (b i) (t i)) atTop (𝓝 (z:ℂ)) ∧
      Tendsto (fun i => (w i).travel (b i) (t i)) atTop (𝓝 (2*(1-z)))) ∧
    (Tendsto (fun i => correlation (w i).corrected (b i) (t i)) atTop (𝓝 (z:ℂ)) ∧
      Tendsto (fun i => (w i).corrected.travel (b i) (t i)) atTop (𝓝 (2*(1-z)))) := by
  have he := drift_window g hc hβ hz hj h₀ hb hw
  have hu := transfer (W:=fun i => probe J Jz m (P i))
    ((raw_local g h₀ J Jz).mono fun _ hi => Expansion.norm hi.1)
    (radius_limit g hc hβ hz hj hm h₀ hb) he.1 ht
  have hv := transfer (W:=fun i => (probe J Jz m (P i)).corrected)
    ((corrected_local g h₀ J Jz).mono fun _ hi => Expansion.norm hi.1)
    (corrected_radius g hc hβ hz hj hm h₀ hb) he.2 ht
  exact ⟨hu,hv⟩

theorem crossover (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 β))
    (ht : Tendsto (fun i => t i/Real.sqrt (n i)) atTop (𝓝 τ)) :
    let z := Real.exp (-(J-Jz)*τ^2/(2*β))
    let w := fun i => probe J Jz m (P i)
    (Tendsto (fun i => correlation (w i) (b i) (t i)) atTop (𝓝 (z:ℂ)) ∧
      Tendsto (fun i => (w i).travel (b i) (t i)) atTop (𝓝 (2*(1-z)))) ∧
    (Tendsto (fun i => correlation (w i).corrected (b i) (t i)) atTop (𝓝 (z:ℂ)) ∧
      Tendsto (fun i => (w i).corrected.travel (b i) (t i)) atTop (𝓝 (2*(1-z)))) := by
  have g := diffuse_of_frob hn hr hg hc hf
  have hu : 4 < β*J := by linarith only [hm.ordered_iff.mp h₀]
  have hw : Tendsto (fun i => |t i| * rate (P i)/n i) atTop (𝓝 0) := by
    have hh := ht.abs.mul (rate_tendsto hn hf)
    rw [mul_zero] at hh
    refine hh.congr fun i => ?_
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),step,div_eq_mul_inv]
    rw [show |t i| * (Real.sqrt (n i))⁻¹ * ((Real.sqrt (n i))⁻¹*rate (P i)) =
        |t i| * rate (P i)*((Real.sqrt (n i))⁻¹)^2 by ring,
      inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv]
  have hh : Tendsto (fun i => t i*(J-Jz)*step (n i)) atTop (𝓝 (τ*(J-Jz))) :=
    (ht.mul_const _).congr fun _ => by rw [step,div_eq_mul_inv];ring
  have hx := (ordered hn hr hg hc hz hj hβ hb hu hf).characteristic hh
  have ha := sub_pos.mpr hj
  rw [show -((τ*(J-Jz))^2)/(2*(β*(J-Jz))) = -(J-Jz)*τ^2/(2*β) by
    field_simp] at hx
  exact motion_of_charge g hc hz hj hβ hm h₀ hb hw hx

theorem charge_decay (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 β))
    (ht : Tendsto (fun i => separation (step (n i)) (T i)) atTop atTop) :
    Tendsto (fun i => characteristic (xxz 0 J Jz (P i)) (jz (n i)) (b i) (T i))
      atTop (𝓝 0) := by
  have g := diffuse_of_frob hn hr hg hc hf
  have hu : 4 < β*J := by linarith only [hm.ordered_iff.mp h₀]
  have hq := (ordered hn hr hg hc hz hj hβ hb hu hf).second
  exact characteristic_decay (W:=fun i => probe J Jz m (P i)) hn hβ
    (mul_pos hβ (sub_pos.mpr hj)) hb (raw_local g h₀ J Jz)
    (radius_limit g hc hβ hz hj hm h₀ hb) hq ht

theorem late_separation {a : ℝ} (hn : Tendsto n atTop atTop) (ha : 0 < a)
    (hw : Tendsto (fun i => |t i| * rate (P i)/n i) atTop (𝓝 0))
    (ht : Tendsto (fun i => |t i| / Real.sqrt (n i)) atTop atTop) :
    Tendsto (fun i => separation (step (n i)) (t i*a*step (n i))) atTop atTop := by
  apply separation_large ((hn.eventually (eventually_gt_atTop 0)).mono fun _ hi => step_pos hi)
  · refine (ht.const_mul_atTop ha).congr fun i => ?_
    rw [abs_mul,abs_mul,abs_of_pos ha,step,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  have hs : Tendsto (fun i => t i/n i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hw
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (n i))]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) (rate_one hi _))
      (Nat.cast_nonneg _)
  have hh := hs.mul_const a
  rw [zero_mul] at hh
  exact hh.congr fun _ => by rw [mul_assoc (_*a),←sq,step_sq];ring

theorem dephasing (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 β))
    (hw : Tendsto (fun i => |t i| * rate (P i)/n i) atTop (𝓝 0))
    (ht : Tendsto (fun i => |t i| / Real.sqrt (n i)) atTop atTop) :
    let w := fun i => probe J Jz m (P i)
    (Tendsto (fun i => correlation (w i) (b i) (t i)) atTop (𝓝 0) ∧
      Tendsto (fun i => (w i).travel (b i) (t i)) atTop (𝓝 2)) ∧
    (Tendsto (fun i => correlation (w i).corrected (b i) (t i)) atTop (𝓝 0) ∧
      Tendsto (fun i => (w i).corrected.travel (b i) (t i)) atTop (𝓝 2)) := by
  have hx := charge_decay hn hr hg hc hz hj hβ hm h₀ hf hb
    (late_separation hn (sub_pos.mpr hj) hw ht)
  have hh := motion_of_charge (diffuse_of_frob hn hr hg hc hf) hc hz hj hβ hm h₀ hb hw
    (z:=0) (by rw [Complex.ofReal_zero];exact hx)
  simpa only [Complex.ofReal_zero,sub_zero,mul_one] using hh

end Squeezing.GraphEnergy.Gaussian
