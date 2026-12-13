module

public import Squeezing.GraphEnergyGaussianSeedAxes
public import Squeezing.GraphEnergyGaussianSeedShear

@[expose] public section

/-!
# The physical covariance determines the thermal response

The scaled second moment of y follows the response with vanishing
absolute error. The mixed moment converges to the susceptibility divided
by the inverse temperature, regardless of the limiting response.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}

theorem square_error {N : ℕ → ℕ} {ρ A B : ∀ i, Op (N i)} {C : ℝ}
    (h : ∀ i, 0 ≤ ρ i) (hb : ∀ᶠ i in atTop, Ward.prepared (ρ i) (A i) ≤ C)
    (he : Tendsto (fun i => Ward.prepared (ρ i) (A i-B i)) atTop (𝓝 0)) :
    Tendsto (fun i => Ward.prepared (ρ i) (B i)^2 - Ward.prepared (ρ i) (A i)^2)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := he.mul_const (2*C+1)
  rw [zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hb,he.eventually_lt_const zero_lt_one] with i hi hi'
  have hu := prepared_reverse (A:=A i) (B:=B i) (h i)
  rw [Function.comp_apply,show ∀ a b : ℝ, a^2-b^2=(a-b)*(a+b) by intros;ring,abs_mul,abs_of_nonneg (add_nonneg Ward.prepared_nonneg Ward.prepared_nonneg),
    abs_sub_comm]
  have hv := (abs_le.mp hu).1
  exact mul_le_mul hu (by linarith only [hv,hi,hi'])
    (add_nonneg Ward.prepared_nonneg Ward.prepared_nonneg) Ward.prepared_nonneg

theorem Reference.y_error (w : Reference s σ) (h : s.Order) (hu : Window s.spacing u) :
    Tendsto (fun n => Ward.prepared (σ n) (signal s u n-yAxis s u n)) atTop (𝓝 0) := by
  exact (w.readout h hu).congr fun n => by rw [yAxis_eq hu]

theorem Reference.shear (w : Reference s σ) (h : s.Order) (hu : Window s.spacing u) :
    Tendsto (fun n => slope s u n * MixedNoise.cross (Seed.measured s σ (duration s u) n))
      atTop (𝓝 (4*χ/β)) := by
  have ht := small_right w.pos (w.charge_limit h) (w.y_error h hu)
  have hs := ((w.signal_cross h hu).sub ht).const_mul 4
  rw [sub_zero,←mul_div_assoc] at hs
  refine hs.congr fun n => ?_
  rw [w.cross_eq,charge_star,mul_sub (charge s n),mean_sub,sub_sub_cancel]

theorem Reference.response (w : Reference s σ) (h : s.Order) (hu : Window s.spacing u) :
    Tendsto (fun n => slope s u n^2 * secondY (Seed.measured s σ (duration s u) n) -
       (4*χ/β)*s.experiments.response n (u n)) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := w.signal_bound h hu
  have ht := (square_error w.pos hc (w.y_error h hu)).const_mul 4
  rw [mul_zero] at ht
  refine ht.congr fun n => ?_
  rw [w.yy_eq,w.signal_sq hu]
  ring

theorem Twirl.second_limit (w : Twirl s σ) (h : s.Order) :
    Tendsto (fun n => secondZ (σ n)) atTop (𝓝 (4*χ/β)) := by
  have ht := ((w.charge_limit h).pow 2).const_mul 4
  rw [Real.sq_sqrt (div_nonneg s.suscept.le s.temp.le),←mul_div_assoc] at ht
  exact ht.congr fun n => (w.zz_eq n).symm

theorem Reference.magnetization (w : Reference s σ) (h : s.Order)
    (hu : Window s.spacing u) :
    Tendsto (fun n => MixedNoise.magnetization (Seed.measured s σ (duration s u) n))
      atTop (𝓝 (2*m)) := by
  refine ((w.contrast h (duration_early hu)).const_mul 2).congr fun _ => ?_
  rw [MixedNoise.magnetization]
  ring

theorem slope_small (hu : Window s.spacing u) : Tendsto (slope s u) atTop (𝓝 0) :=
  ((duration_long hu).const_mul_atTop s.signal).const_div_atTop χ


end Squeezing.Velocity.Pointer.Seed
