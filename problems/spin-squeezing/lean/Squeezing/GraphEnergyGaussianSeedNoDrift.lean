module

public import Squeezing.GraphEnergyGaussianSeedCovariance
public import Squeezing.GraphEnergyGaussianSeedBias

@[expose] public section

/-!
# The small mean of the normalized transverse velocity

An aligned reference lets us insert the corrected raising spin to the
left of a charged increment. The resulting invariant mean vanishes by
the constant equilibrium test. Thus the normalized y component has
vanishing mean even without reflection symmetry.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}


theorem Twirl.weighted_drift (w : Twirl s σ) (h : s.Order) (hu : Window s.spacing u) :
    Tendsto (fun n => mean (σ n) (star (pointerSpin s n)*signal s u n)) atTop (𝓝 0) := by
  let b := fun n => (s.experiments.m n).frame
  have hs := s.experiments.ordered (s.static h) b
  have ht := (drift_limit hs hu).div_const (β/χ)
  rw [zero_div] at ht
  refine ht.congr fun n => ?_
  have ha : Charged (jz (s.f.sites n)) (pointerSpin s n) 1 :=
    Charged.one (magnet s n).raises
  have hi := (ha.adjoint (s.transverse n).hQ).mul (physical_charge hu n)
  rw [neg_add_cancel] at hi
  rw [w.invariant _ _ (Charged.zero.mp hi)]
  have hh := increment_mean (b n) s.temp s.experiments.ratio (s.spacing.pos n) (u n)
  rw [Sample.spectrum,←hh,mul_div_cancel_left₀ _ s.experiments.ratio.ne']
  rfl

theorem Reference.no_drift (w : Reference s σ) (h : s.Order) (hu : Window s.spacing u) :
    Tendsto (fun n => mean (σ n) (signal s u n)) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := w.signal_bound h hu
  have he : Tendsto (fun n => Ward.prepared (σ n) (pointerSpin s n-1)) atTop (𝓝 0) :=
    w.corrected h
  have ht := (w.weighted_drift h hu).sub (small_left w.pos he hc)
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  rw [star_minus,star_one,sub_mul,one_mul,mean_sub,sub_sub_cancel]

theorem Reference.mean_y (w : Reference s σ) (h : s.Order) (hu : Window s.spacing u) :
    Tendsto (fun n => slope s u n * mean (Seed.measured s σ (duration s u) n) (jy (s.f.sites n))
      / Real.sqrt (s.f.sites n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => mean (σ n) (signal s u n-yAxis s u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => prepared_mean (w.pos n) (w.trace n))
      (w.y_error h hu)
  have ht := (w.no_drift h hu).sub he
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  rw [mean_sub,sub_sub_cancel,yAxis,translate_smul,mean_scale,mean_scale,Seed.measured,after_mean,
    show s.spacing.step n = (Real.sqrt (s.f.sites n))⁻¹ from rfl]
  ring

def Unbiased (s : Spin.System β χ m) : Prop :=
  Tendsto (fun n => gibbs (s.f.H n) (jz (s.f.sites n)) β / Real.sqrt (s.f.sites n))
    atTop (𝓝 0)

theorem Twirl.mean_z (w : Twirl s σ) (hz : Unbiased s) :
    Tendsto (fun n => mean (σ n) (jz (s.f.sites n))/Real.sqrt (s.f.sites n))
      atTop (𝓝 0) := by
  unfold Unbiased at hz
  exact hz.congr fun n => by rw [w.invariant n _ (Commute.refl _)]


end Squeezing.Velocity.Pointer.Seed
