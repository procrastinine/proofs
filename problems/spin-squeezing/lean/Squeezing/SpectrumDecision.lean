module

public import Squeezing.SpectrumTwoTimes

@[expose] public section

/-!
# Two equilibrium echoes of ordinary spin decide the early response
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs Ward
open scoped InnerProductSpace
variable {β χ m : ℝ}
namespace Spin

open Real
namespace System

variable (s : System β χ m)

/-- The observable is (X+iY)/(mN), with no radial correction. -/
def echo (n : ℕ) (u : ℝ) := (s.transverse n).echo (plane (s.f.sites n) m)
  β (u*(χ*Real.sqrt (s.f.sites n))) (u*(Real.sqrt (s.f.sites n))⁻¹)

def Passes (u : ℝ) := Tendsto (fun n => s.echo n u) atTop (𝓝 0)
def Two := s.Passes (2*π) ∧ s.Passes (2*π*√2)

theorem error_small (h : s.Order) :
    Tendsto (fun n => ‖(s.transverse n).A‖^2*(s.transverse n).radial β)
      atTop (𝓝 0) := by
  have ht := h.radius.const_mul (1+m⁻¹^2)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => mul_nonneg (sq_nonneg _) (rad_nonneg _ _)) (fun n =>
      mul_le_mul_of_nonneg_right (s.bound n) (rad_nonneg _ _))

theorem echo_test (h : s.Order) (u : ℝ) :
    s.Passes u ↔ Tendsto (fun n => s.experiments.test n u) atTop (𝓝 0) := by
  have hh (n : ℕ) : β/(β/χ*s.spacing.step n) = χ*Real.sqrt (s.f.sites n) := by
    have ht := s.temp
    have hx := s.suscept
    have hs := s.volume n
    change β/(β/χ*(Real.sqrt (s.f.sites n))⁻¹) = _
    field_simp
  have ht (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 0)) :
      Tendsto (fun n => 2*v n+8*(‖(s.transverse n).A‖^2*(s.transverse n).radial β))
        atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using (hv.const_mul 2).add ((s.error_small h).const_mul 8)
  constructor
  · intro he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht _ he)
      (fun n => Magnet.echo_nonneg _ _ _ _ _) (fun n => ?_)
    rw [Sample.test,hh]
    exact (s.transverse n).adjusted_echo β _ _
  intro he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht _ he)
    (fun n => Magnet.echo_nonneg _ _ _ _ _) (fun n => ?_)
  rw [Sample.test,hh]
  exact (s.transverse n).raw_echo β _ _

theorem line_two (h : s.Order) (b : ∀ n, (s.experiments.m n).Frame) :
    Line (fun n => (s.experiments.spectrum b n).law) ↔ s.Two := by
  have hn (n : ℕ) : ‖(s.experiments.m n).A‖ ≤ correctedBudget m⁻¹ :=
    Ward.Expansion.norm (corrected_local (s.sites n) s.signal).1
  rw [s.experiments.test_line (s.static h) b hn,Two,s.echo_test h,s.echo_test h]

theorem two_all (h : s.Order) : s.Two ↔ ∀ u : ℝ, s.Passes u := by
  refine ⟨fun he u => ?_,fun he => ⟨he _,he _⟩⟩
  let b := fun n => (s.experiments.m n).frame
  rw [s.echo_test h,←s.experiments.test_iff b]
  exact ((s.line_two h b).mpr he).comparisons _

/-- The late phase comparisons and the early normalized response refer
to the same physical Hamiltonians and the same Gibbs ensembles. -/
theorem two_iff (h : s.Order) :
    s.Two ↔ ∃ u : ℕ → ℝ, Window s.spacing u ∧
      Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1) := by
  let b := fun n => (s.experiments.m n).frame
  rw [←s.line_two h b,←(s.experiments.ordered (s.static h) b).line_iff]
  exact exists_congr fun _ => and_congr_right fun hu => by
    rw [s.experiments.response_eq b hu]

theorem two_joint (h : s.Order) (b : ∀ n, (s.experiments.m n).Frame) :
    s.Two ↔ Tendsto (fun n => (s.experiments.spectrum b n).law.joint)
      atTop (𝓝 (jointNormal (β/χ))) := by
  rw [s.two_iff h,s.experiments.motion_iff (s.static h) b]

/-- This last equivalence uses the transfer from equilibrium motion
to the covariance of the prepared spin state. -/
theorem two_gain (h : s.Order) (w : (ℕ → ℝ) → ℕ → Readout)
    (hw : ∀ u, Window s.spacing u →
      Entries (w u) (fun n => s.experiments.response n (u n)) (2*m) (4*χ/β)) :
    s.Two ↔ ∃ u, Window s.spacing u ∧ Gain (w u) := by
  let b := fun n => (s.experiments.m n).frame
  rw [s.two_joint h b,s.experiments.gain_iff (s.static h) b w hw]

end System

end Spin

end Squeezing.RotationSpectrum
