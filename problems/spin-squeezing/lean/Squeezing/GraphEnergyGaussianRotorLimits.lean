module

public import Squeezing.GraphEnergyGaussianRotorPhysical

@[expose] public section

/-!
# Vanishing velocity error on easy-plane graphs

The same finite torque estimate controls both the ordinary spin and
its cubic correction. The normalization by the limiting moment stays
fixed as the Gibbs temperature varies with the graph.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology
variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b t : ℕ → ℝ} {J Jz m β c : ℝ}

theorem diffuse_of_frob (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0)) :
    Diffuse P c := by
  refine ⟨hn,hc.le,hr,hg,?_⟩
  have ht := hf.mul (step_tendsto hn)
  rw [zero_mul] at ht
  exact ht.congr fun k => by
    rw [div_eq_mul_inv,step,mul_assoc,←sq,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv]

theorem cost_limit {r : ℕ → ℝ} {R : ℝ} {X H : ∀ i, Op (n i)}
    (hw : Tendsto (fun i => |t i| * rate (P i)/n i) atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 R))
    (he : ∀ᶠ i in atTop, prepared (base (H i) (b i)) (X i) ≤ r i*rate (P i)/n i) :
    Tendsto (fun i => |t i| * prepared (base (H i) (b i)) (X i))
      atTop (𝓝 0) := by
  have ht := hr.mul hw
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) prepared_nonneg) _ ht
  filter_upwards [he] with i hi
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg (t i))).trans_eq (by ring)

theorem drift_window (g : Diffuse P c) (hc : 0 < c) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (h₀ : 0 < m) (hb : Tendsto b atTop (𝓝 β))
    (hw : Tendsto (fun i => |t i| * rate (P i)/n i) atTop (𝓝 0)) :
    let ρ := fun i => base (xxz 0 J Jz (P i)) (b i)
    let w := fun i => probe J Jz m (P i)
    Tendsto (fun i => |t i| * prepared (ρ i) (driftError (w i) (J-Jz)))
        atTop (𝓝 0) ∧
      Tendsto (fun i => |t i| * prepared (ρ i) (driftError (w i).corrected (J-Jz)))
        atTop (𝓝 0) := by
  have hJ := hz.trans_lt hj
  have hu := half_pos (mul_pos hβ hJ)
  have ht : Tendsto (fun i => torqueCost J Jz (b i) c) atTop (𝓝 (torqueCost J Jz β c)) :=
    WeightedTorque.prefactor_tendsto hj hu hc hb (limit_tendsto Jz hu hc hb)
  have hr : Tendsto (fun i => rawCost (torqueCost J Jz (b i) c) m (J-Jz)) atTop
      (𝓝 (rawCost (torqueCost J Jz β c) m (J-Jz))) :=
    ((ht.const_mul 2).add_const (|J-Jz|/2)).mul_const m⁻¹
  have hx : Tendsto (fun i => correctedCost J Jz (b i) c m) atTop
      (𝓝 (correctedCost J Jz β c m)) :=
    (hr.const_mul (2+3*m⁻¹^2)).add_const (10*driftCost J Jz m (J-Jz)*m⁻¹^2)
  dsimp only
  constructor
  · apply cost_limit hw hr
    filter_upwards [g.regular,g.gap,g.growing.eventually (eventually_gt_atTop 0),
      hb.eventually_const_lt hβ] with i hi hg hn hp
    obtain ⟨_,hm⟩ := phase_exists (half_pos (mul_pos hp hJ))
    exact (raw_pair hi hg hn hc hp hz hj hm h₀).1
  apply cost_limit hw hx
  filter_upwards [g.regular,g.gap,g.growing.eventually (eventually_gt_atTop 0),
    hb.eventually_const_lt hβ] with i hi hg hn hp
  obtain ⟨_,hm⟩ := phase_exists (half_pos (mul_pos hp hJ))
  exact corrected_estimate hi hg hn hc hp hz hj hm h₀

theorem drift_limits (g : Diffuse P c) (hc : 0 < c) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (h₀ : 0 < m) (hb : Tendsto b atTop (𝓝 β))
    (hf : Tendsto (fun i => frob (P i)/Real.sqrt (n i)) atTop (𝓝 0)) :
    let ρ := fun i => base (xxz 0 J Jz (P i)) (b i)
    let w := fun i => probe J Jz m (P i)
    Tendsto (fun i => prepared (ρ i) (driftError (w i) (J-Jz)) / step (n i))
        atTop (𝓝 0) ∧
      Tendsto (fun i => prepared (ρ i) (driftError (w i).corrected (J-Jz)) / step (n i))
        atTop (𝓝 0) := by
  have ht : Tendsto (fun i => |Real.sqrt (n i)| * rate (P i)/n i) atTop (𝓝 0) := by
    refine (rate_tendsto g.growing hf).congr' ?_
    filter_upwards [g.growing.eventually (eventually_gt_atTop 0)] with i hi
    rw [step,abs_of_nonneg (Real.sqrt_nonneg _)]
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_comm]
  have hh := drift_window g hc hβ hz hj h₀ hb ht
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _),step,div_inv_eq_mul,mul_comm] using hh

theorem corrected_radius (g : Diffuse P c) (hc : 0 < c) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun i => (probe J Jz m (P i)).corrected.radial (b i)) atTop (𝓝 0) := by
  have ht := (radius_limit g hc hβ hz hj hm h₀ hb).const_mul (Radius.coeff (1+m⁻¹^2)^2)
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => Spin.rad_nonneg _ _) _ ht
  filter_upwards [g.growing.eventually (eventually_gt_atTop 0)] with i hi
  exact (probe J Jz m (P i)).radial_bound (b i) (le_add_of_nonneg_right (sq_nonneg _))
    ((pow_le_pow_left₀ (norm_nonneg _) (Spin.norm_plane hi h₀) 2).trans
      (le_add_of_nonneg_left zero_le_one))

theorem raw_local (g : Diffuse P c) (h₀ : 0 < m) (J Jz : ℝ) :
    ∀ᶠ i in atTop, Average (probe J Jz m (P i)).A 2 m⁻¹ (n i) ∧
      Average (star (probe J Jz m (P i)).A) 2 m⁻¹ (n i) ∧
      Expansion (probe J Jz m (P i)).H 2 (interactionCost J Jz) (interactionCost J Jz*n i) := by
  filter_upwards [g.regular,g.sizes.eventually (eventually_gt_atTop 0)] with i hi hn
  obtain ⟨ha,hb⟩ := Spin.plane_local (by exact_mod_cast hn : 0 < n i) h₀
  exact ⟨ha.larger (by decide) le_rfl hn,hb.larger (by decide) le_rfl hn,expansion hi J Jz⟩

theorem corrected_local (g : Diffuse P c) (h₀ : 0 < m) (J Jz : ℝ) :
    ∀ᶠ i in atTop, Average (probe J Jz m (P i)).corrected.A 3 (Spin.correctedBudget m⁻¹) (n i) ∧
      Average (star (probe J Jz m (P i)).corrected.A) 3 (Spin.correctedBudget m⁻¹) (n i) ∧
      Expansion (probe J Jz m (P i)).corrected.H 3 (interactionCost J Jz)
        (interactionCost J Jz*n i) := by
  filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0)] with i hi hn
  obtain ⟨ha,hb⟩ := Spin.corrected_local hn h₀
  exact ⟨ha,hb,(expansion hi J Jz).grow (by decide) le_rfl le_rfl⟩

end Squeezing.GraphEnergy.Gaussian
