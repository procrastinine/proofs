module

public import Squeezing.VelocityPointerOrientation

@[expose] public section

/-!
# An oriented spin ensemble for every ordered system

The sample is fixed before a time is chosen. Radial concentration
transfers from the Gibbs state because the measured ensemble has a
bounded workload. The polynomially corrected spin then also converges
to one in the prepared root mean square.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m}

def oriented (s : Spin.System β χ m) (n : ℕ) := sample (s.f.H n) (s.sites n) β

def pulses (s : Spin.System β χ m) (n : ℕ) := mixture (s.sites n)

theorem oriented_trace (s : Spin.System β χ m) (n : ℕ) : basisTrace (oriented s n) = 1 :=
  sample_trace (s.f.hermitian n) _ _

theorem oriented_fixed (s : Spin.System β χ m) (n : ℕ) :
    Compatible (s.f.H n) (jz (s.f.sites n)) (oriented s n) (pulses s n) β :=
  sample_compatible (s.f.hermitian n) _ _

theorem oriented_positive (s : Spin.System β χ m) (n : ℕ) : 0 ≤ oriented s n :=
  (oriented_fixed s n).positive

theorem oriented_inputs (s : Spin.System β χ m) : Inputs s.experiments (oriented s) (pulses s) :=
  Eventually.of_forall (oriented_fixed s)

theorem oriented_work (h : s.Order) :
    ∃ B, ∀ᶠ n in atTop, workload (s.f.H n) (pulses s n) β ≤ B := by
  obtain ⟨k,K,_,he⟩ := h.bounded
  exact ⟨_,he.mono fun n hn => sample_work (s.f.hermitian n) (s.sites n) hn s.temp⟩

theorem corrected_bound (s : Spin.System β χ m) (n : ℕ) :
    ‖(s.experiments.m n).A‖ ≤ Spin.correctedBudget m⁻¹ :=
  Expansion.norm (Spin.corrected_local (s.sites n) s.signal).1

theorem raw_charge (s : Spin.System β χ m) (n : ℕ) :
    Charged (jz (s.f.sites n)) (Spin.plane (s.f.sites n) m) 1 :=
  Charged.one (Spin.raises _ _)

theorem oriented_radius (h : s.Order) :
    Tendsto (fun n => Ward.prepared (oriented s n)
      (1-star (Spin.plane (s.f.sites n) m)*Spin.plane (s.f.sites n) m)) atTop (𝓝 0) := by
  obtain ⟨B,hw⟩ := oriented_work h
  refine direct_limit s.f.hermitian (fun n => (s.transverse n).hQ) s.temp.le
    (Eventually.of_forall (oriented_fixed s)) hw (r:=0) ?_ (C:=1+m⁻¹*m⁻¹) ?_ ?_
  · intro n
    exact (Charged.identity _).sub
      (Charged.zero.mpr ((raw_charge s n).invariant (s.transverse n).hQ))
  · refine Eventually.of_forall fun n => Multiplier.bounded (s.f.hermitian n) ?_
    have hm := Spin.norm_plane (s.sites n) s.signal
    refine (norm_sub_le _ _).trans (add_le_add norm_one.le ((norm_mul_le _ _).trans ?_))
    rw [Magnet.star_norm]
    exact mul_le_mul hm hm (norm_nonneg _) ((norm_nonneg _).trans hm)
  have hb := h.radius.sqrt
  rw [Real.sqrt_zero] at hb
  refine hb.congr fun n => ?_
  rw [←thermal_neg (s.f.hermitian n),neg_sub]
  rfl

theorem oriented_center (h : s.Order) :
    Tendsto (fun n => Ward.prepared (oriented s n) (Spin.plane (s.f.sites n) m-1))
      atTop (𝓝 0) := by
  have ht := (s.spacing.small.const_mul (52/m)).add (oriented_radius h)
  rw [mul_zero,zero_add] at ht
  refine squeeze_zero (fun _ => Ward.prepared_nonneg) (fun n => ?_) ht
  have he := sample_center (s.f.hermitian n) (s.sites n) s.signal β
  rw [div_eq_mul_inv (52/m)] at he
  exact he

theorem oriented_corrected (h : s.Order) :
    Tendsto (fun n => Ward.prepared (oriented s n) (correct (Spin.plane (s.f.sites n) m) - 1))
      atTop (𝓝 0) := by
  have ht := (oriented_center h).add (((oriented_radius h).const_mul m⁻¹).const_mul ‖(2:ℂ)⁻¹‖)
  rw [mul_zero,mul_zero,add_zero] at ht
  refine squeeze_zero (fun _ => Ward.prepared_nonneg) (fun n => ?_) ht
  exact (correct_center (oriented_positive s n) (Spin.plane _ m)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Spin.norm_plane (s.sites n) s.signal) Ward.prepared_nonneg)
      (norm_nonneg _)) _)

def duration (s : Spin.System β χ m) (u : ℕ → ℝ) (n : ℕ) :=
  u n * (β / (β/χ * s.spacing.step n))

theorem duration_eq (s : Spin.System β χ m) (u : ℕ → ℝ) (n : ℕ) :
    duration s u n = χ*u n*Real.sqrt (s.f.sites n) := by
  have hβ := s.temp
  have hχ := s.suscept
  unfold duration
  change u n * (β/(β/χ*(Real.sqrt (s.f.sites n))⁻¹)) = _
  field_simp

variable {u : ℕ → ℝ}

theorem duration_pos (hu : Window s.spacing u) (n : ℕ) : 0 < duration s u n := by
  rw [duration_eq]
  exact mul_pos (mul_pos s.suscept (hu.pos _)) (Real.sqrt_pos.mpr (s.volume _))

theorem duration_long (hu : Window s.spacing u) : Tendsto (duration s u) atTop atTop := by
  have ht : Tendsto (fun n => s.spacing.step n / u n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu.long,Eventually.of_forall fun n =>
      div_pos (s.spacing.pos n) (hu.pos n)⟩
  refine (Tendsto.const_mul_atTop s.suscept (tendsto_inv_nhdsGT_zero.comp ht)).congr fun n => ?_
  rw [duration_eq,Function.comp_apply,inv_div]
  change χ * (u n / (Real.sqrt (s.f.sites n))⁻¹) = _
  rw [div_inv_eq_mul,mul_assoc]

theorem duration_early (hu : Window s.spacing u) :
    Tendsto (fun n => duration s u n / Real.sqrt (s.f.sites n)) atTop (𝓝 0) := by
  have ht := hu.small.const_mul χ
  rw [mul_zero] at ht
  refine ht.congr fun n => ?_
  rw [duration_eq,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (s.volume n)).ne']

end Squeezing.Velocity.Pointer
