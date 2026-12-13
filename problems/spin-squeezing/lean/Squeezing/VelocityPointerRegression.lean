module

public import Squeezing.VelocityPointerSystem

@[expose] public section

/-!
# From saturation of the spectrum to a measured linear combination

In a useful time window the corrected finite difference and the observed
spin are both close to the rescaled axial charge in the measured ensemble.
The resulting estimate involves the actual total spins and dynamics.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {u : ℕ → ℝ}

def signal (s : Spin.System β χ m) (u : ℕ → ℝ) (n : ℕ) : Op (s.f.sites n) :=
  increment (s.experiments.m n) β (β/χ) (s.spacing.step n) (u n)

theorem signal_eq (_hu : Window s.spacing u) (n : ℕ) :
    signal s u n = (χ:ℂ) • jump (s.f.H n) (correct (Spin.plane (s.f.sites n) m))
      (Real.sqrt (s.f.sites n)) (duration s u n) := by
  unfold signal increment
  rw [jump_formula,smul_smul]
  have hχ : (χ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s.suscept.ne'
  have hr : ((Real.sqrt (s.f.sites n):ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (s.volume _)).ne'
  have he : -Complex.I / (u n:ℂ) = (χ:ℂ) * (-Complex.I *
      (↑(Real.sqrt (s.f.sites n)/duration s u n):ℂ)) := by
    rw [duration_eq,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul]
    field_simp
  rw [he]
  rfl

theorem signal_charge (hu : Window s.spacing u) (n : ℕ) :
    Charged (s.experiments.m n).Q (signal s u n) 1 := by
  rw [signal_eq hu]
  exact (jump_charge (s.f.hermitian n) (s.axial n)
    (Charged.one (s.transverse n).correct_raise)).smul _

theorem signal_bound (h : s.Order) (hu : Window s.spacing u) :
    ∃ C, ∀ᶠ n in atTop, Multiplier (s.experiments.m n).H (signal s u n) β C := by
  obtain ⟨k,K,p⟩ := h.path (duration_long hu) (duration_early hu)
  refine ⟨‖(χ:ℂ)‖*speedCost (k+(k+k)) K (2*Spin.correctedBudget m⁻¹) β,?_⟩
  filter_upwards [p.corrected_speed] with n hn
  rw [signal_eq hu]
  exact hn.left.smul (s.f.hermitian n) _

set_option maxHeartbeats 600000 in
theorem signal_regression (h : s.Order) (hu : Window s.spacing u)
    (hp : Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1)) :
    Tendsto (fun n => Ward.prepared (oriented s n)
      (signal s u n - axial (jz (s.f.sites n)) (s.spacing.step n))) atTop (𝓝 0) := by
  let b := fun n => (s.experiments.m n).frame
  obtain ⟨C,hm⟩ := signal_bound h hu
  obtain ⟨M,hw⟩ := oriented_work h
  have hs := s.static h
  have hd := Eventually.of_forall (f:=atTop) (corrected_bound s)
  have hz := normtest hs hu hp hd
  have ho := state_tail_limit hs hu hp b (R:=fun n => Real.sqrt (s.f.sites n))
    (fun n => spacing_large (s.sites n)) (fun _ => rfl)
    (X:=fun n => spinX (s.f.sites n)) (Y:=fun n => spinY (s.f.sites n))
    (fun n => meterX (s.sites n)) (fun n => meterY (s.sites n))
    (fun n => spinX_slow (s.sites n)) (fun n => spinY_slow (s.sites n))
  exact transferred (s:=s.experiments) (σ:=oriented s) (T:=pulses s)
    (F:=signal s u) (A:=fun n => (s.experiments.m n).A) (C:=C) (M:=M) (D:=Spin.correctedBudget m⁻¹)
    b (oriented_inputs s) (Eventually.of_forall (oriented_trace s)) hw
    (signal_charge hu) hm (fun n => Charged.one (s.experiments.m n).raises) hd
    (oriented_corrected h) hz (thermal_tails hs hu hp b) ho

theorem oriented_readout (h : s.Order) (hu : Window s.spacing u) :
    Tendsto (fun n => Ward.prepared (oriented s n)
      (signal s u n - (χ:ℂ) • observed (s.f.H n) (Spin.plane (s.f.sites n) m)
        (Real.sqrt (s.f.sites n)) (duration s u n))) atTop (𝓝 0) := by
  obtain ⟨k,K,p⟩ := h.path (duration_long hu) (duration_early hu)
  obtain ⟨B,hw⟩ := oriented_work h
  have hh := p.direct_readout
    (fun n => (s.transverse n).hQ) s.axial (raw_charge s)
    (Eventually.of_forall (oriented_fixed s)) hw (D:=52/m)
    (Eventually.of_forall fun n => sample_skew (s.f.hermitian n) (s.sites n) s.signal β)
  have hv := multiple_limit (Eventually.of_forall (oriented_positive s)) (χ:ℂ) hh
  refine hv.congr fun n => ?_
  rw [signal_eq hu,scalar_sub]

def trial (N : ℕ) (a : ℝ) := (a:ℂ) • jy N - jz N

def slope (s : Spin.System β χ m) (u : ℕ → ℝ) (n : ℕ) := χ / (m * duration s u n)

theorem observed_form (hu : Window s.spacing u) (n : ℕ) :
    (χ:ℂ) • observed (s.f.H n) (Spin.plane (s.f.sites n) m)
      (Real.sqrt (s.f.sites n)) (duration s u n) - axial (jz (s.f.sites n)) (s.spacing.step n) =
    (s.spacing.step n:ℂ) • translate (s.f.H n) (trial (s.f.sites n) (slope s u n))
      (duration s u n) := by
  rw [Spin.plane_observed _ (s.sites n) s.signal (duration_pos hu n),trial,translate_sub,
    translate_smul,translate_unchanged (s.f.hermitian n) (s.axial n),scalar_sub,axial,
    smul_smul,smul_smul]
  have he : (χ:ℂ) * (↑(m*duration s u n*Real.sqrt (s.f.sites n)):ℂ)⁻¹ =
      (s.spacing.step n:ℂ) * (slope s u n:ℂ) := by
    rw [Complex.ofReal_mul,show s.spacing.step n=(Real.sqrt (s.f.sites n))⁻¹ from rfl,slope,
      Complex.ofReal_div,Complex.ofReal_inv,mul_inv]
    ring
  rw [he]

theorem observed_regression (h : s.Order) (hu : Window s.spacing u)
    (hp : Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1)) :
    Tendsto (fun n => Ward.prepared (oriented s n)
      ((s.spacing.step n:ℂ) • translate (s.f.H n)
        (trial (s.f.sites n) (slope s u n)) (duration s u n))) atTop (𝓝 0) := by
  have hh := sub_limit (Eventually.of_forall (oriented_positive s)) (signal_regression h hu hp)
    (oriented_readout h hu)
  refine hh.congr fun n => ?_
  rw [←observed_form hu]
  congr 1
  rw [sub_sub_sub_cancel_left]

end Squeezing.Velocity.Pointer
