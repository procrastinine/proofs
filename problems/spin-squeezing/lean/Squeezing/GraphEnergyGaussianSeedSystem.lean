module

public import Squeezing.GraphEnergyGaussianSeedReference

@[expose] public section

/-!
# A single preparation for every ordered spin family

The initial ensemble is specified by the Hamiltonian and inverse
temperature alone. The phase reference does not depend on the readout
time, the ordered moment or the susceptibility. Evolution preserves its
twirl even at times well outside the squeezing interval.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}


def oriented (s : Spin.System β χ m) (n : ℕ) := spinSample (s.f.H n) (s.sites n) β

theorem twirl (s : Spin.System β χ m) : Twirl s (oriented s) :=
  ⟨fun _ => spin_positive _ _ _,fun n => spin_trace (s.f.hermitian n) _ _,
    fun n _ => spin_fixed (s.f.hermitian n) _ _⟩

theorem noise_bound {N k : ℕ} {K : ℝ} {H : Op N} (h : H.toLinearMap.IsSymmetric)
    (hn : 0 < N) (e : Expansion H k K (K*N)) (hβ : 0 < β) :
    Ward.prepared (spinSample H hn β) (jy N) ≤ price k K β / 2 * Real.sqrt N := by
  obtain ⟨S,w⟩ := Absolute.exists_absolute (Spin.plane N 1)
  have he := (phase_error h hn e hβ zero_lt_one w).1
  have hN := volume_pos hn
  have hr := Real.sqrt_pos.mpr hN
  rw [Spin.plane_imaginary,prepared_smul (spin_positive _ _ _),norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,one_mul,abs_of_pos hN,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_ofNat,div_one] at he
  field_simp at he
  apply le_of_mul_le_mul_left _ hr
  rw [←mul_assoc,mul_right_comm,Real.mul_self_sqrt hN.le]
  linarith

theorem reference (h : s.Order) : Reference s (oriented s) := by
  obtain ⟨k,K,_,hb⟩ := h.bounded
  have w := twirl s
  refine ⟨w,?_,price k K β / 2,hb.mono fun n hn =>
    noise_bound (s.f.hermitian n) (s.sites n) hn s.temp⟩
  have ht := (s.spacing.small.const_mul (price k K β / m)).add (w.radius h)
  rw [mul_zero,zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => Ward.prepared_nonneg) ?_ ht
  filter_upwards [hb] with n hn
  obtain ⟨S,hw⟩ := Absolute.exists_absolute (Spin.plane (s.f.sites n) m)
  have hf := (phase_error (s.f.hermitian n) (s.sites n) hn s.temp s.signal hw).2
  rw [div_eq_mul_inv (price k K β / m)] at hf
  have he : Spin.plane (s.f.sites n) m-1 =
      (Spin.plane (s.f.sites n) m-S)+(S-1) := by abel
  rw [he]
  exact (Ward.prepared_add (w.pos n)).trans (add_le_add hf (radial_prepared (w.pos n) hw))

def measured (s : Spin.System β χ m) (σ : ∀ n, Op (s.f.sites n)) (t : ℕ → ℝ) (n : ℕ) :=
  evolve (propagator (s.f.H n) (t n)) (σ n)

theorem Twirl.measured (w : Twirl s σ) (t : ℕ → ℝ) : Twirl s (Seed.measured s σ t) := by
  refine ⟨fun n => after_positive (w.pos n) _,
    fun n => after_trace (w.trace n) (propagator_unitary (s.f.hermitian n) _),?_⟩
  intro n A ha
  have hc := (Charged.zero.mpr ha).translate (s.f.hermitian n) (s.axial n) (t n)
  rw [Seed.measured,after_mean,w.invariant n _ (Charged.zero.mp hc),stationary (s.f.hermitian n)]

theorem Reference.contrast (w : Reference s σ) (h : s.Order)
    (he : Tendsto (fun n => t n / Real.sqrt (s.f.sites n)) atTop (𝓝 0)) :
    Tendsto (fun n => mean (Seed.measured s σ t n) (jx (s.f.sites n))/(s.f.sites n:ℝ))
      atTop (𝓝 m) := by
  apply ((w.measured t).center_iff h).mp
  have hm : Tendsto (fun n => Ward.prepared (σ n)
      (translate (s.f.H n) (Spin.plane (s.f.sites n) m) (t n) -
        Spin.plane (s.f.sites n) m)) atTop (𝓝 0) := by
    refine (motion_thermal h he).congr fun n => ?_
    exact ((((raw_charge s n).translate (s.f.hermitian n) (s.axial n) (t n)).sub
      (raw_charge s n)).fixed (s.transverse n).hQ (w.invariant n)).symm
  have ht := add_limit (Eventually.of_forall w.pos) hm w.center
  refine ht.congr fun n => ?_
  rw [sub_add_sub_cancel,Seed.measured,after_rms (s.f.hermitian n),translate_sub,
    translate_unchanged (s.f.hermitian n) (Commute.one_right _)]


end Squeezing.Velocity.Pointer.Seed
