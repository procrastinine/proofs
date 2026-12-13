module

public import Squeezing.VelocityPointerLimit

@[expose] public section

/-!
# A thermal norm test from saturation

For normalized charge q and time u, saturation of the thermal displacement
determines the entire finite difference, including its phase. The clipped
estimate controls the error before any uniform operator bound is used.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

section Finite

variable {N : ℕ} {m : Magnet N} {β r ε u : ℝ}

def axial (Q : Op N) (ε : ℝ) := (ε:ℂ) • Q

def capped (b : m.Frame) (ε k : ℝ) :=
  spectral b.B (fun i => clip k (ε*b.charge i))

def increment (m : Magnet N) (β r ε u : ℝ) :=
  (-Complex.I / u) • (m.changeAt (u*(β/(r*ε))))

theorem axial_level (b : m.Frame) (ε : ℝ) (i : b.ι) :
    axial m.Q ε (b.B i) = (↑(ε*b.charge i):ℂ) • b.B i := by
  rw [axial,smul_apply,b.hq,smul_smul,Complex.ofReal_mul]

theorem capped_level (b : m.Frame) (ε k : ℝ) (i : b.ι) :
    capped b ε k (b.B i) = (clip k (ε*b.charge i):ℂ) • b.B i := spectral_level _ _ _

theorem capped_norm (b : m.Frame) (ε : ℝ) {k : ℝ} (hk : 0 ≤ k) : ‖capped b ε k‖ ≤ k :=
  spectral_norm _ hk (fun _ => abs_clip hk _)

theorem tail_sq (b : m.Frame) (hβ : 0 < β) (hr : 0 < r) (he : 0 < ε) (k : ℝ) :
    thermal m.H (axial m.Q ε - capped b ε k) β ^ 2 = tailMoment (b.data hβ hr he) k := by
  rw [thermal_sq m.hH,b.weighted,tailMoment]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Magnet.expval_sq,sub_apply,axial_level,capped_level,←sub_smul,←Complex.ofReal_sub,
    norm_smul,b.B.norm_eq_one,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem residual_entry (b : m.Frame) (β r ε u k : ℝ) (i j : b.ι) :
    b.entry (increment m β r ε u - m.A*capped b ε k) i j =
      (chord u (β/(r*ε)*(b.E j-b.E i)) - (clip k (ε*b.charge i):ℂ))*b.entry m.A i j := by
  rw [Magnet.Frame.entry,sub_apply,inner_sub_right,increment,smul_apply,inner_smul_right,
    mul_apply_eq_comp,capped_level,map_smul,inner_smul_right]
  change (-Complex.I / u) * b.entry (m.changeAt _) i j - _ * b.entry m.A i j = _
  rw [b.change_entry,chord,mul_assoc u]
  ring

theorem residual_sq (b : m.Frame) (hβ : 0 < β) (hr : 0 < r) (he : 0 < ε) (k u : ℝ) :
    r*thermal m.H (increment m β r ε u - m.A*capped b ε k) β ^ 2 =
      regression (b.data hβ hr he).law k u := by
  rw [thermal_sq m.hH,b.forward,regression,Gibbs.average,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residual_entry,norm_mul,mul_pow]
  change _ = r*b.prob β i*‖b.entry m.A i j‖^2*
    ‖chord u (β/(r*ε)*(b.E j-b.E i)) - (clip k (ε*b.charge i):ℂ)‖^2
  ring

end Finite

variable {d : Scale} {β r : ℝ} {s : Sample d β r} {u : ℕ → ℝ}

theorem thermal_tails (h : Static s) (hu : Window d u)
    (hp : Tendsto (fun n => s.response n (u n)) atTop (𝓝 1)) (b : ∀ n, (s.m n).Frame) :
    Tendsto (fun z => thermal (s.m z.2).H
      (axial (s.m z.2).Q (d.step z.2) - capped (b z.2) (d.step z.2) z.1) β)
      successive (𝓝 0) := by
  rw [s.response_eq b hu] at hp
  apply vanish_sq (Eventually.of_forall fun _ => thermal_nonneg)
  exact (tail_limit (s.ordered h b) hu hp).congr fun z =>
    (tail_sq (b z.2) s.temp s.ratio (d.pos z.2) z.1).symm

theorem thermal_regression (h : Static s) (hu : Window d u)
    (hp : Tendsto (fun n => s.response n (u n)) atTop (𝓝 1)) (b : ∀ n, (s.m n).Frame) :
    Tendsto (fun z => thermal (s.m z.2).H
      (increment (s.m z.2) β r (d.step z.2) (u z.2) -
       (s.m z.2).A*capped (b z.2) (d.step z.2) z.1) β)
      successive (𝓝 0) := by
  rw [s.response_eq b hu] at hp
  apply vanish_sq (Eventually.of_forall fun _ => thermal_nonneg)
  have hh := (regression_limit (s.ordered h b) hu hp).div_const r
  rw [zero_div] at hh
  refine hh.congr fun z => ?_
  rw [Sample.spectrum,←residual_sq,mul_div_cancel_left₀ _ s.ratio.ne']

theorem normtest (h : Static s) (hu : Window d u)
    (hp : Tendsto (fun n => s.response n (u n)) atTop (𝓝 1))
    {C : ℝ} (ha : ∀ᶠ n in atTop, ‖(s.m n).A‖ ≤ C) :
    Tendsto (fun n => thermal (s.m n).H (increment (s.m n) β r (d.step n) (u n) -
      (s.m n).A*axial (s.m n).Q (d.step n)) β) atTop (𝓝 0) := by
  let b := fun n => (s.m n).frame
  have hh := (thermal_regression h hu hp b).add ((thermal_tails h hu hp b).const_mul C)
  rw [mul_zero,add_zero] at hh
  apply project
  refine squeeze_zero' (Eventually.of_forall fun _ => thermal_nonneg) ?_ hh
  filter_upwards [size.eventually ha] with z hz
  have he (A X q c : Op (s.size z.2)) : X-A*q = (X-A*c)-A*(q-c) := by rw [mul_sub]; abel
  rw [he _ _ _ (capped (b z.2) (d.step z.2) z.1)]
  exact (thermal_sub (s.m z.2).hH).trans (add_le_add_right
    ((thermal_mul (s.m z.2).hH).trans (mul_le_mul_of_nonneg_right hz thermal_nonneg)) _)

end Squeezing.Velocity.Pointer
