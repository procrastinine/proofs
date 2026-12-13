module

public import Squeezing.GraphEnergyGaussianSeedMatrix
public import Squeezing.GraphEnergyGaussianSeedReadout
public import Squeezing.GraphEnergyGaussianSeedVariance

@[expose] public section

/-!
# Thermal norms of the charge and the measured increment

The thermal response gives the squared norm of the increment in every
ensemble with the same twirl. The bounded speed estimate also shows that
multiplying this increment on the left by a bounded charge tail costs
arbitrarily little at large clipping radius.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}


def magnet (s : Spin.System β χ m) (n : ℕ) : Magnet (s.f.sites n) := s.experiments.m n

def charge (s : Spin.System β χ m) (n : ℕ) :=
  axial (jz (s.f.sites n)) (s.spacing.step n)

def cutCharge (s : Spin.System β χ m) (z : ℝ × ℕ) : Op (s.f.sites z.2) :=
  capped (magnet s z.2).frame (s.spacing.step z.2) z.1

def cutRest (s : Spin.System β χ m) (z : ℝ × ℕ) : Op (s.f.sites z.2) :=
  1-gate (magnet s z.2).frame (s.spacing.step z.2) z.1

def pointerSpin (s : Spin.System β χ m) (n : ℕ) : Op (s.f.sites n) :=
  (s.experiments.m n).A

theorem charge_star (s : Spin.System β χ m) (n : ℕ) :
    star (charge s n) = charge s n := by
  have hs : star (jz (s.f.sites n)) = jz (s.f.sites n) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (s.transverse n).hQ
  rw [charge,axial,star_const,Complex.star_def,Complex.conj_ofReal,hs]

theorem Twirl.charge_limit (w : Twirl s σ) (h : s.Order) :
    Tendsto (fun i => Ward.prepared (σ i) (charge s i)) atTop (𝓝 (Real.sqrt (χ/β))) := by
  refine (w.axial_rms h).congr fun n => ?_
  rw [charge,axial,prepared_smul (w.pos n),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (s.spacing.pos n),div_eq_mul_inv,mul_comm]
  rfl

theorem physical_charge (hu : Window s.spacing u) (n : ℕ) :
    Charged (jz (s.f.sites n)) (signal s u n) 1 := signal_charge hu n

theorem increment_sq {d : Scale} {r : ℝ} (a : Sample d β r) (n : ℕ) (y : ℝ) :
    thermal (a.m n).H (increment (a.m n) β r (d.step n) y) β ^ 2 =
      1/r * a.response n y := by
  rw [increment,thermal_smul (a.m n).hH,mul_pow,thermal_sq (a.m n).hH,
    norm_div,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,
    Sample.response,Magnet.travel]
  have hr := a.ratio
  rw [one_pow,←mul_div_assoc (1/r) (r*_ : ℝ),←mul_assoc (1/r) r,one_div r,
    inv_mul_cancel₀ hr.ne',one_mul]
  ring

theorem Twirl.signal_sq (w : Twirl s σ) (hu : Window s.spacing u) (n : ℕ) :
    Ward.prepared (σ n) (signal s u n)^2 = χ/β * s.experiments.response n (u n) := by
  rw [(physical_charge hu n).fixed (s.transverse n).hQ (w.invariant n)]
  have he := increment_sq s.experiments n (u n)
  rw [one_div,inv_div] at he
  exact he

theorem signal_speed (h : s.Order) (hu : Window s.spacing u) :
    ∃ C, ∀ᶠ n in atTop, Speed (s.f.H n) (signal s u n) β C := by
  obtain ⟨k,K,p⟩ := h.path (duration_long hu) (duration_early hu)
  refine ⟨‖(χ:ℂ)‖*speedCost (k+(k+k)) K (2*Spin.correctedBudget m⁻¹) β,?_⟩
  filter_upwards [p.corrected_speed] with n hn
  rw [signal_eq hu]
  exact hn.smul (s.f.hermitian _) _

theorem Twirl.signal_bound (w : Twirl s σ) (h : s.Order) (hu : Window s.spacing u) :
    ∃ C, ∀ᶠ n in atTop, Ward.prepared (σ n) (signal s u n) ≤ C := by
  obtain ⟨C,hc⟩ := signal_speed h hu
  refine ⟨C,hc.mono fun n hn => ?_⟩
  rw [(physical_charge hu n).fixed (s.transverse n).hQ (w.invariant n)]
  exact hn.size

theorem thermal_gate_limit (h : s.Order) :
    Tendsto (fun z => thermal (s.f.H z.2) (cutRest s z) β) successive (𝓝 0) := by
  have w := twirl s
  have hh := (cut.const_div_atTop (2:ℝ)).mul ((w.charge_limit h).comp size)
  rw [zero_mul] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => thermal_nonneg) ?_ hh
  filter_upwards [cut.eventually (eventually_gt_atTop (0:ℝ))] with z hz
  have ha := (Charged.zero.mpr (Commute.refl (jz (s.f.sites z.2)))).smul
    (s.spacing.step z.2:ℂ)
  change _ ≤ 2/z.1 * Ward.prepared (oriented s z.2) ((s.spacing.step z.2:ℂ) • jz _)
  rw [ha.fixed (s.transverse z.2).hQ (w.invariant _)]
  exact gate_tail (magnet s z.2).frame (s.spacing.step z.2) β hz

theorem Twirl.gated (w : Twirl s σ) (h : s.Order) (hu : Window s.spacing u) :
    Tendsto (fun z => Ward.prepared (σ z.2) (cutRest s z * signal s u z.2))
      successive (𝓝 0) := by
  obtain ⟨C,hc⟩ := signal_speed h hu
  have hn : ∀ᶠ z in successive, ‖cutRest s z‖ ≤ 2 :=
    (cut.eventually (eventually_ge_atTop (0:ℝ))).mono fun z hz =>
      gate_rest_norm (magnet s z.2).frame (s.spacing.step z.2) hz
  have ht := Speed.right_limit (D:=fun z : ℝ × ℕ => signal s u z.2)
    (size.eventually hc) hn (thermal_gate_limit h)
  refine ht.congr fun z => ?_
  have hv : Charged (jz (s.f.sites z.2)) (cutRest s z) 0 :=
    gate_rest_charge (magnet s z.2).frame (s.spacing.step z.2) z.1
  have ha := hv.mul (physical_charge hu z.2)
  exact (ha.fixed (s.transverse z.2).hQ (w.invariant _)).symm


end Squeezing.Velocity.Pointer.Seed
