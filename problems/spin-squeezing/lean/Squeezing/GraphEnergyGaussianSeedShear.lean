module

public import Squeezing.GraphEnergyGaussianSeedSignal

@[expose] public section

/-!
# Universal shear of an ordered spin reference

Clip the charge before inserting the aligned spin. At each fixed clipping
radius the extra factor costs a vanishing error. For the discarded part
we keep the full charge on one side of Cauchy–Schwarz and multiply the
increment by the bounded gate defect on the other side. This avoids any
assumption on uniform integrability of the squared charge.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}

section
variable {α : Type*} {l : Filter α} {N : α → ℕ} {ρ A B : ∀ i, Op (N i)} {C L : ℝ}

theorem small_left (h : ∀ i, 0 ≤ ρ i)
    (ha : Tendsto (fun i => Ward.prepared (ρ i) (A i)) l (𝓝 0))
    (hb : ∀ᶠ i in l, Ward.prepared (ρ i) (B i) ≤ C) :
    Tendsto (fun i => mean (ρ i) (star (A i) * B i)) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := ha.mul_const C
  rw [zero_mul] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (hb.mono fun i hi => (prepared_inner (h i)).trans
      (mul_le_mul_of_nonneg_left hi Ward.prepared_nonneg)) ht

theorem small_right (h : ∀ i, 0 ≤ ρ i)
    (ha : Tendsto (fun i => Ward.prepared (ρ i) (A i)) l (𝓝 L))
    (hb : Tendsto (fun i => Ward.prepared (ρ i) (B i)) l (𝓝 0)) :
    Tendsto (fun i => mean (ρ i) (star (A i) * B i)) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := ha.mul hb
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => abs_nonneg _) (fun i => prepared_inner (h i)) ht

end

theorem cut_star (s : Spin.System β χ m) (z : ℝ × ℕ) :
    star (cutCharge s z) = cutCharge s z := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  exact fun v w => (spectral_move _ _ v w).symm

theorem cut_identity (s : Spin.System β χ m) (z : ℝ × ℕ) (hz : 0 ≤ z.1) :
    charge s z.2 * cutRest s z = charge s z.2 - cutCharge s z := by
  rw [cutRest,mul_sub,mul_one,cutCharge]
  have he := gate_clips (magnet s z.2).frame (s.spacing.step z.2) hz
  rw [←he]
  rfl

theorem raised (s : Spin.System β χ m) (z : ℝ × ℕ) :
    Charged (jz (s.f.sites z.2)) (pointerSpin s z.2 * cutCharge s z) 1 := by
  have ha : Charged (jz (s.f.sites z.2)) (pointerSpin s z.2) 1 :=
    Charged.one (magnet s z.2).raises
  have hc : Charged (jz (s.f.sites z.2)) (cutCharge s z) 0 :=
    capped_charge (magnet s z.2).frame _ _
  simpa only [add_zero] using ha.mul hc

theorem Twirl.clipped_cross (w : Twirl s σ) (h : s.Order) (hu : Window s.spacing u) :
    Tendsto (fun z => mean (σ z.2)
      (star (pointerSpin s z.2 * cutCharge s z) * signal s u z.2))
      successive (𝓝 (χ/β)) := by
  let b := fun n => (s.experiments.m n).frame
  have hs := s.experiments.ordered (s.static h) b
  have ht := (chord_cross_limit hs hu).div_const (β/χ)
  rw [one_div,inv_div] at ht
  refine ht.congr fun z => ?_
  have ha := (raised s z).adjoint (s.transverse z.2).hQ
  have hi := ha.mul (physical_charge hu z.2)
  rw [neg_add_cancel] at hi
  rw [w.invariant _ _ (Charged.zero.mp hi)]
  have hh := increment_inner (b z.2) s.temp s.experiments.ratio (s.spacing.pos z.2)
      z.1 (u z.2)
  change chordCross (s.experiments.spectrum b z.2).law z.1 (u z.2) / (β/χ) = _
  rw [Sample.spectrum,←hh,mul_div_cancel_left₀ _ s.experiments.ratio.ne']
  rfl

theorem Reference.signal_cross (w : Reference s σ) (h : s.Order)
    (hu : Window s.spacing u) :
    Tendsto (fun n => mean (σ n) (charge s n * signal s u n)) atTop (𝓝 (χ/β)) := by
  obtain ⟨C,hc⟩ := w.signal_bound h hu
  let b := fun n => (s.experiments.m n).frame
  have hm := move_limit b (s:=s.experiments) (A:=fun n => (s.experiments.m n).A)
      (fun n => Charged.one (s.experiments.m n).raises)
      (Eventually.of_forall w.pos) (Eventually.of_forall w.trace)
      (Eventually.of_forall (corrected_bound s)) (w.corrected h)
  change Tendsto (fun z => Ward.prepared (σ z.2)
    (pointerSpin s z.2 * cutCharge s z - cutCharge s z)) successive (𝓝 0) at hm
  have hs : ∀ z : ℝ × ℕ, 0 ≤ σ z.2 := fun _ => w.pos _
  have hv := small_left (l:=successive) (N:=fun z => s.f.sites z.2) (ρ:=fun z => σ z.2)
    (A:=fun z => pointerSpin s z.2 * cutCharge s z - cutCharge s z)
    (B:=fun z => signal s u z.2) hs hm (size.eventually hc)
  have ht := small_right (l:=successive) (N:=fun z => s.f.sites z.2) (ρ:=fun z => σ z.2)
    (A:=fun z => charge s z.2) (B:=fun z => cutRest s z * signal s u z.2) hs
    ((w.charge_limit h).comp size) (w.gated h hu)
  have hh := ((w.clipped_cross h hu).sub hv).add ht
  rw [sub_zero,add_zero] at hh
  apply project
  refine hh.congr' ?_
  filter_upwards [cut.eventually (eventually_ge_atTop (0:ℝ))] with z hz
  rw [star_minus,cut_star,charge_star,sub_mul,mean_sub,←mul_assoc,cut_identity s z hz,
    sub_mul,mean_sub]
  abel


end Squeezing.Velocity.Pointer.Seed
