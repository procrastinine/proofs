module

public import Squeezing.GraphEnergyGaussianRotorCorrelation

@[expose] public section

/-!
# Characteristic functions and Gibbs correlations

Order and locality alone force decay of the unweighted Gibbs charge
transform at all frequencies separated from the reciprocal lattice.
The additional thermal equation of motion then transfers the charge
limit to the full complex spin correlation.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology
variable {n : ℕ → ℕ} {W : ∀ i, Magnet (n i)} {b T t : ℕ → ℝ}
  {β a r C K : ℝ} {k : ℕ} {z : ℂ}

theorem characteristic_decay (hn : Tendsto n atTop atTop) (hβ : 0 < β)
    (hr : 0 < r) (hb : Tendsto b atTop (𝓝 β))
    (hl : ∀ᶠ i in atTop, Average (W i).A k C (n i) ∧
      Average (star (W i).A) k C (n i) ∧ Expansion (W i).H k K (K*n i))
    (hx : Tendsto (fun i => (W i).radial (b i)) atTop (𝓝 0))
    (hq : Tendsto (fun i => gibbs (W i).H ((W i).Q^2) (b i)/n i) atTop (𝓝 (1/r)))
    (ht : Tendsto (fun i => separation (step (n i)) (T i)) atTop atTop) :
    Tendsto (fun i => characteristic (W i).H (W i).Q (b i) (T i)) atTop (𝓝 0) := by
  obtain ⟨f,d,hf,h₁,h₂⟩ := positive_parameters hn hβ hb
  have hd : ∀ᶠ i in atTop, d.step i^2 = (n i:ℝ)⁻¹ :=
    h₂.mono fun i hi => (congrArg (·^2) hi.symm).trans (step_sq _)
  have hs := thermal_order (fun i => (W i).frame) hβ hr hf (hb.congr' h₁) hd hl
    (hx.congr' (h₁.mono fun _ hi => by rw [hi]))
    (hq.congr' (h₁.mono fun _ hi => by rw [hi]))
  have hu : Tendsto (fun i => separation (d.step i) (T i)) atTop atTop :=
    ht.congr' (h₂.mono fun _ hi => by rw [hi])
  have hv := (hs.oscillation_decay hu 0).abs.add
    (hs.oscillation_decay hu (-(Real.pi/2))).abs
  rw [abs_zero,add_zero] at hv
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hv
  filter_upwards [h₁,h₂] with i hi hh
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_eq
  rw [characteristic_re (W i).frame,characteristic_im (W i).frame,hi]
  simp only [Gibbs.mean,Magnet.Frame.data,add_zero,←sub_eq_add_neg,Real.cos_sub_pi_div_two,
    charge,hh]
  rfl

theorem intensity_limit (hx : Tendsto (fun i => (W i).radial (b i)) atTop (𝓝 0)) :
    Tendsto (fun i => (W i).intensity (W i).A (b i)) atTop (𝓝 1) := by
  have ht := hx.sqrt
  rw [Real.sqrt_zero] at ht
  apply (tendsto_const_nhds (x:=(1:ℝ))).congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro i
  have d := gibbs_density (W i).hH (b i)
  have hh := prepared_mean (A:=star (W i).A*(W i).A-1) d.positive d.trace
  rw [mean_sub,mean_one d.trace,base_mean (W i).hH,prepared,base_mean (W i).hH] at hh
  rw [dist_comm,Real.dist_eq]
  exact hh

theorem transfer (hc : ∀ᶠ i in atTop, ‖(W i).A‖ ≤ C)
    (hx : Tendsto (fun i => (W i).radial (b i)) atTop (𝓝 0))
    (he : Tendsto (fun i => |t i| * prepared (base (W i).H (b i)) (driftError (W i) a))
      atTop (𝓝 0))
    (ht : Tendsto (fun i => characteristic (W i).H (W i).Q (b i) (t i*a*step (n i)))
      atTop (𝓝 z)) :
    Tendsto (fun i => correlation (W i) (b i) (t i)) atTop (𝓝 z) ∧
      Tendsto (fun i => (W i).travel (b i) (t i)) atTop (𝓝 (2*(1-z.re))) := by
  have hu := (he.const_mul C).add hx.sqrt
  rw [mul_zero,Real.sqrt_zero,add_zero] at hu
  have hs : Tendsto (fun i => correlation (W i) (b i) (t i)) atTop (𝓝 z) := by
    apply ht.congr_dist
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hu
    filter_upwards [hc] with i hi
    rw [dist_comm,dist_eq_norm]
    exact (correlation_bound (W i) (b i) a (t i)).trans (add_le_add
      (mul_le_mul_of_nonneg_right hi (mul_nonneg (abs_nonneg _) prepared_nonneg)) le_rfl)
  have hr := ((intensity_limit hx).sub (Complex.continuous_re.continuousAt.tendsto.comp hs)).const_mul 2
  exact ⟨hs,hr.congr fun _ => (travel_correlation _ _ _).symm⟩

end Squeezing.GraphEnergy.Gaussian
