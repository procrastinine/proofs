module

public import Squeezing.GraphEnergyGaussianSeedSpin
public import Squeezing.VelocityPointerContrast

@[expose] public section

/-!
# Which preparations have sufficient orientation?

For an ordered spin system, agreement with the Gibbs ensemble on
charge-invariant observables fixes the radius. Therefore saturation of
the mean spin along the x axis is equivalent to concentration of the
normalized complex spin at one. The stronger bound needed on the y
component is only that its second moment be extensive.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}


structure Twirl (s : Spin.System β χ m) (σ : ∀ n, Op (s.f.sites n)) : Prop where
  pos : ∀ n, 0 ≤ σ n
  trace : ∀ n, basisTrace (σ n) = 1
  invariant : ∀ n T, Commute (jz (s.f.sites n)) T → mean (σ n) T = gibbs (s.f.H n) T β

structure Reference (s : Spin.System β χ m) (σ : ∀ n, Op (s.f.sites n)) : Prop
    extends Twirl s σ where
  center : Tendsto (fun n => Ward.prepared (σ n) (Spin.plane (s.f.sites n) m-1)) atTop (𝓝 0)
  transverse : ∃ D, ∀ᶠ n in atTop, Ward.prepared (σ n) (jy (s.f.sites n)) ≤
    D * Real.sqrt (s.f.sites n)

theorem Twirl.radius (w : Twirl s σ) (h : s.Order) :
    Tendsto (fun n => Ward.prepared (σ n)
      (1-star (Spin.plane (s.f.sites n) m)*Spin.plane (s.f.sites n) m)) atTop (𝓝 0) := by
  have hb := h.radius.sqrt
  rw [Real.sqrt_zero] at hb
  refine hb.congr fun n => ?_
  have hq := (s.transverse n).hQ
  have ha := (Charged.identity _).sub (Charged.zero.mpr ((raw_charge s n).invariant hq))
  rw [ha.fixed hq (w.invariant n),←thermal_neg (s.f.hermitian n),neg_sub]
  rfl

theorem Twirl.center_iff (w : Twirl s σ) (h : s.Order) :
    Tendsto (fun n => Ward.prepared (σ n) (Spin.plane (s.f.sites n) m-1)) atTop (𝓝 0) ↔
    Tendsto (fun n => mean (σ n) (jx (s.f.sites n))/(s.f.sites n:ℝ)) atTop (𝓝 m) := by
  have he (n : ℕ) : mean (σ n) (jx (s.f.sites n))/(s.f.sites n:ℝ) =
      m*mean (σ n) (Spin.plane (s.f.sites n) m) := by
    simpa only [translate_zero] using Spin.mean_plane (w.pos n) s.signal 0 (s.f.H n)
  constructor
  · intro hc
    have ht := hc.const_mul m
    rw [mul_zero] at ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
    rw [Real.dist_eq,he,←mul_sub_one,abs_mul,abs_of_pos s.signal]
    apply mul_le_mul_of_nonneg_left _ s.signal.le
    rw [←mean_one (w.trace n)]
    exact prepared_change (w.pos n) (w.trace n)
  intro hp
  have hh := hp.div_const m
  rw [div_self s.signal.ne'] at hh
  have ho : Tendsto (fun n => mean (σ n) (Spin.plane (s.f.sites n) m)) atTop (𝓝 1) := by
    refine hh.congr fun n => ?_
    rw [he,mul_div_cancel_left₀ _ s.signal.ne']
  have hr : Tendsto (fun n => mean (σ n)
      (star (Spin.plane (s.f.sites n) m)*Spin.plane (s.f.sites n) m)) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (w.radius h)
    rw [dist_comm,Real.dist_eq,←mean_one (w.trace n)]
    exact prepared_change (w.pos n) (w.trace n)
  have ht := (((hr.sub ho).sub ho).add_const 1).sqrt
  rw [sub_self,sub_add_cancel,Real.sqrt_zero] at ht
  refine ht.congr fun n => ?_
  rw [Ward.prepared,star_minus,star_one,sub_mul,mul_sub,mul_one,one_mul,mean_sub,mean_sub,
    mean_sub,Ward.mean_star (w.pos n),mean_one (w.trace n)]
  congr 1
  ring

theorem Reference.corrected (w : Reference s σ) (h : s.Order) :
    Tendsto (fun n => Ward.prepared (σ n) (correct (Spin.plane (s.f.sites n) m)-1))
      atTop (𝓝 0) := by
  have ht := w.center.add (((w.radius h).const_mul m⁻¹).const_mul ‖(2:ℂ)⁻¹‖)
  rw [mul_zero,mul_zero,add_zero] at ht
  refine squeeze_zero (fun _ => Ward.prepared_nonneg) (fun n => ?_) ht
  exact (correct_center (w.pos n) (Spin.plane _ m)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Spin.norm_plane (s.sites n) s.signal) Ward.prepared_nonneg)
      (norm_nonneg _)) _)


end Squeezing.Velocity.Pointer.Seed
