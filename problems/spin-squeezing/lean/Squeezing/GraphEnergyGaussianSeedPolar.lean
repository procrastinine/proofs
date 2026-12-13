module

public import Squeezing.GraphEnergyGaussianSeedContrast

@[expose] public section

/-!
# From correlations to polarization for varying inverse temperature

The exact-twirl ensemble can be formed at the actual temperature of
each finite graph. The passage from a thermal correlation to a measured
planar spin is valid for arbitrary times and all sequences of inverse
temperatures approaching an ordered point.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b t : ℕ → ℝ} {J Jz m β c : ℝ}


def purified (J Jz : ℝ) (P : ∀ i, Mat (n i)) (hp : ∀ i, 0 < n i)
    (b : ℕ → ℝ) (i : ℕ) :=
  Seed.spinSample (xxz 0 J Jz (P i)) (hp i) (b i)

def observed (J Jz : ℝ) (P : ∀ i, Mat (n i)) (hp : ∀ i, 0 < n i)
    (b t : ℕ → ℝ) (i : ℕ) :=
  evolve (propagator (xxz 0 J Jz (P i)) (t i)) (purified J Jz P hp b i)

theorem purified_alignment (g : Diffuse P c) (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hp : ∀ i, 0 < n i) (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun i => prepared (purified J Jz P hp b i) (Spin.plane (n i) m-1))
      atTop (𝓝 0) := by
  have hl : Tendsto (fun i => Seed.price 2 (interactionCost J Jz) (b i))
      atTop (𝓝 (Seed.price 2 (interactionCost J Jz) β)) := by
    have hh : Continuous (Seed.price 2 (interactionCost J Jz)) := by
      unfold Seed.price Velocity.rootCost
      fun_prop
    exact (hh.tendsto β).comp hb
  have hr := (radius_limit g hc hβ hz hj hm h₀ hb).sqrt
  have ht := ((hl.div_const m).div_atTop (Real.tendsto_sqrt_atTop.comp g.sizes)).add hr
  rw [Real.sqrt_zero,zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => prepared_nonneg) ?_ ht
  filter_upwards [g.regular,hb.eventually_const_lt hβ] with i hi hi'
  obtain ⟨S,hw⟩ := Absolute.exists_absolute (Spin.plane (n i) m)
  have hf := (Seed.phase_error (ferro_symm J Jz (P i)) (hp i) (expansion hi J Jz)
    hi' h₀ hw).2
  have hs := Seed.spin_positive (xxz 0 J Jz (P i)) (hp i) (b i)
  have he : Spin.plane (n i) m-1 = (Spin.plane (n i) m-S)+(S-1) := by abel
  rw [he]
  refine (prepared_add hs).trans (add_le_add hf ((radial_prepared hs hw).trans_eq ?_))
  let w := probe J Jz m (P i)
  have hg := (Charged.identity _).sub (Charged.zero.mpr w.invariant)
  change prepared (Seed.spinSample w.H (hp i) (b i)) (1-star w.A*w.A) = _
  rw [hg.fixed w.hQ (fun _ => Seed.spin_fixed w.hH (hp i) (b i)),
    ←Velocity.thermal_neg w.hH,neg_sub]
  rfl

theorem measured_polarization {z : ℝ} (g : Diffuse P c) (hc : 0 < c)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hp : ∀ i, 0 < n i) (hb : Tendsto b atTop (𝓝 β))
    (ht : Tendsto (fun i => correlation (probe J Jz m (P i)) (b i) (t i)) atTop (𝓝 (z:ℂ))) :
    let σ := observed J Jz P hp b t
    Tendsto (fun i => mean (σ i) (jx (n i))/n i) atTop (𝓝 (m*z)) ∧
    Tendsto (fun i => mean (σ i) (jy (n i))/n i) atTop (𝓝 0) := by
  have hr := purified_alignment g hc hz hj hβ hm h₀ hp hb
  let w := fun i => probe J Jz m (P i)
  let σ := purified J Jz P hp b
  have hσ (i) : 0 ≤ σ i := Seed.spin_positive _ _ _
  have hs (c : ℂ) : Tendsto (fun i => mean (σ i) (c • (w i).evolved (t i)))
      atTop (𝓝 (c*(z:ℂ)).re) := by
    have hh := hr.mul_const (‖c‖*m⁻¹)
    rw [zero_mul] at hh
    have hct := (Complex.continuous_re.tendsto _).comp (ht.const_mul c)
    simp only [Function.comp_def] at hct
    refine hct.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun i => ?_) hh)
    rw [dist_comm,Real.dist_eq]
    exact (mean_correlation (w i) (hσ i) (Seed.spin_trace (w i).hH (hp i) (b i))
      (fun _ => Seed.spin_fixed (w i).hH (hp i) (b i)) (t i) c).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Spin.norm_plane (hp i) h₀)
        (norm_nonneg _)) prepared_nonneg)
  have hx := (hs 1).const_mul m
  have hy := (hs (-Complex.I)).const_mul m
  rw [one_mul,Complex.ofReal_re] at hx
  simp only [neg_mul,Complex.neg_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,mul_zero] at hy
  constructor
  · refine hx.congr fun i => ?_
    rw [observed,after_mean,Spin.mean_plane (hσ i) h₀,one_smul]
    rfl
  refine hy.congr fun i => ?_
  rw [observed,after_mean,mean_y_plane (hσ i) h₀]
  rfl


end Squeezing.GraphEnergy.Gaussian
