module

public import Squeezing.GraphEnergyGaussianSeedSystem
public import Squeezing.VelocityPointerWitness

@[expose] public section

/-!
# Readout for every phase reference with the same twirl

The clipped regression error has charge one, so its mean square is
exactly the equilibrium error. The charge tail also has unchanged mean
square. Moving the clipped charge through the aligned spin relates the
regression error to the measured transverse component.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}


theorem Reference.regression (w : Reference s σ) (h : s.Order) (hu : Window s.spacing u)
    (hp : Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1)) :
    Tendsto (fun n => Ward.prepared (σ n)
      (signal s u n - axial (jz (s.f.sites n)) (s.spacing.step n))) atTop (𝓝 0) := by
  let b := fun n => (s.experiments.m n).frame
  let A : ∀ n, Op (s.f.sites n) := fun n => (s.experiments.m n).A
  let C : ∀ z : ℝ × ℕ, Op (s.f.sites z.2) := fun z => capped (b z.2) (s.spacing.step z.2) z.1
  let Z := fun n => axial (jz (s.f.sites n)) (s.spacing.step n)
  have hs := s.static h
  have hσ : ∀ᶠ z in successive, 0 ≤ σ z.2 := Eventually.of_forall fun z => w.pos _
  have ht : Tendsto (fun z => Ward.prepared (σ z.2) (Z z.2-C z)) successive (𝓝 0) := by
    refine (thermal_tails hs hu hp b).congr fun z => ?_
    exact ((Charged.zero.mpr (remnant_fixed (b z.2) _ _)).fixed
      (s.transverse z.2).hQ (w.invariant _)).symm
  have hf : Tendsto (fun z => Ward.prepared (σ z.2)
      (signal s u z.2 - A z.2 * C z)) successive (𝓝 0) := by
    refine (thermal_regression hs hu hp b).congr fun z => ?_
    have ha := (Charged.one (s.experiments.m z.2).raises).mul
      (capped_charge (b z.2) (s.spacing.step z.2) z.1)
    rw [add_zero] at ha
    exact (((signal_charge hu z.2).sub ha).fixed
      (s.transverse z.2).hQ (w.invariant _)).symm
  have hm := move_limit b (A:=fun n => (s.experiments.m n).A)
    (fun n => Charged.one (s.experiments.m n).raises)
    (Eventually.of_forall w.pos) (Eventually.of_forall w.trace)
    (Eventually.of_forall (corrected_bound s)) (w.corrected h)
  apply project
  refine (sub_limit hσ (add_limit hσ hf hm) ht).congr fun z => ?_
  change Ward.prepared (σ z.2) ((signal s u z.2 - A z.2*C z + (A z.2*C z - C z)) -
    (Z z.2-C z)) = _
  rw [sub_add_sub_cancel,sub_sub_sub_cancel_right]

theorem Reference.readout (w : Reference s σ) (h : s.Order) (hu : Window s.spacing u) :
    Tendsto (fun n => Ward.prepared (σ n)
      (signal s u n - (χ:ℂ) • observed (s.f.H n) (Spin.plane (s.f.sites n) m)
        (Real.sqrt (s.f.sites n)) (duration s u n))) atTop (𝓝 0) := by
  obtain ⟨D,hy⟩ := w.transverse
  obtain ⟨k,K,p⟩ := h.path (duration_long hu) (duration_early hu)
  have hh := p.readout (M:=2*D/m) (fun i => (s.transverse i).hQ) s.axial
    (raw_charge s) w.pos w.invariant (hy.mono fun n hn =>
      Spin.plane_aligned (w.pos n) (s.sites n) s.signal hn)
  refine (multiple_limit (Eventually.of_forall w.pos) (χ:ℂ) hh).congr fun n => ?_
  rw [signal_eq hu,scalar_sub]

theorem Reference.output_regression (w : Reference s σ) (h : s.Order) (hu : Window s.spacing u)
    (hp : Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1)) :
    Tendsto (fun n => Ward.prepared (Seed.measured s σ (duration s u) n)
      ((s.spacing.step n:ℂ) • trial (s.f.sites n) (slope s u n))) atTop (𝓝 0) := by
  have hh := sub_limit (Eventually.of_forall w.pos) (w.regression h hu hp) (w.readout h hu)
  refine hh.congr fun n => ?_
  rw [Seed.measured,after_rms (s.f.hermitian n),translate_smul,←observed_form hu,
    sub_sub_sub_cancel_left]

def Squeezes (s : Spin.System β χ m) (σ : ∀ n, Op (s.f.sites n)) (t : ℕ → ℝ) : Prop :=
  ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Witness (measured s σ t n) (q n)

theorem Reference.witness (w : Reference s σ) (h : s.Order) (hu : Window s.spacing u)
    (hp : Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1)) :
    Seed.Squeezes s σ (duration s u) := by
  have ht := (((w.output_regression h hu hp).const_mul (1+1/(2*(m/2)))).div_const (m/2)).pow 2
  rw [mul_zero,zero_div,zero_pow (by decide : 2 ≠ 0)] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [(w.contrast h (duration_early hu)).eventually_const_lt (half_lt_self s.signal)]
    with n hn
  have v := w.measured (duration s u)
  exact trial_witness (s.sites n) (v.pos n) (v.trace n) (half_pos s.signal)
    ((lt_div_iff₀ (s.volume n)).mp hn).le _


end Squeezing.Velocity.Pointer.Seed
