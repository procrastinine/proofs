module

public import Squeezing.VelocityPointerWitness
public import Squeezing.SpectrumDecision

@[expose] public section

/-!
# Equilibrium spectrum implies squeezing on the measured spins

The Gibbs sample undergoes one fixed finite measurement and an outcome
dependent rotation about the conserved charge. For every sequence of
observation times on which the normalized displacement saturates its
bound, the unconditional output gives a physical squeezing witness.
No spin inversion symmetry is assumed.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {u : ℕ → ℝ}

def cost (s : Spin.System β χ m) (u : ℕ → ℝ) (n : ℕ) :=
  squeezeCost (m/2) (Ward.prepared (output s n (duration s u n))
    ((s.spacing.step n:ℂ) • trial (s.f.sites n) (slope s u n)))

theorem cost_limit (h : s.Order) (hu : Window s.spacing u)
    (hp : Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1)) :
    Tendsto (cost s u) atTop (𝓝 0) := by
  have hh := (((output_regression h hu hp).const_mul (1+1/(2*(m/2)))).div_const (m/2)).pow 2
  rw [mul_zero,zero_div,zero_pow (by decide : 2 ≠ 0)] at hh
  exact hh

theorem witness (h : s.Order) (hu : Window s.spacing u) :
    ∀ᶠ n in atTop, Witness (output s n (duration s u n)) (cost s u n) := by
  have hm : 0 < m/2 := half_pos s.signal
  filter_upwards [(contrast h (duration_early hu)).eventually_const_lt (half_lt_self s.signal)]
    with n hn
  exact trial_witness (s.sites n) (output_positive s _ _) (output_trace s _ _) hm
    ((lt_div_iff₀ (s.volume n)).mp hn).le _

def Squeezes (s : Spin.System β χ m) (t : ℕ → ℝ) : Prop :=
  ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Witness (output s n (t n)) (q n)

theorem direct (h : s.Order) (hu : Window s.spacing u)
    (hp : Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1)) :
    Squeezes s (duration s u) := ⟨cost s u,cost_limit h hu hp,witness h hu⟩

theorem scalable (h : s.Order) (he : s.Two) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun n => t n / Real.sqrt (s.f.sites n)) atTop (𝓝 0) ∧
      (∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ t n →
        |mean (output s n x) (jx (s.f.sites n))/(s.f.sites n:ℝ)-m| < a) ∧
      Squeezes s t := by
  obtain ⟨u,hu,hp⟩ := (s.two_iff h).mp he
  refine ⟨duration s u,duration_pos hu,duration_long hu,duration_early hu,?_,direct h hu hp⟩
  intro a ha
  filter_upwards [contrast_uniform h (duration_early hu) a ha] with n hn
  simpa only [abs_of_pos (duration_pos hu n)] using hn

theorem line_squeezes (h : s.Order) (b : ∀ n, (s.experiments.m n).Frame)
    (hl : Line (fun n => (s.experiments.spectrum b n).law)) :
    ∃ u : ℕ → ℝ, Window s.spacing u ∧ Squeezes s (duration s u) := by
  obtain ⟨u,hu,hp⟩ := (s.two_iff h).mp ((s.line_two h b).mp hl)
  exact ⟨u,hu,direct h hu hp⟩

theorem all_windows (h : s.Order) (b : ∀ n, (s.experiments.m n).Frame)
    (hl : Low s.spacing (fun n => (s.experiments.spectrum b n).law) 1)
    (hu : Window s.spacing u) :
    Squeezes s (duration s u) :=
  direct h hu ((s.experiments.full_motion_iff (s.static h) b).mpr hl u hu)

end Squeezing.Velocity.Pointer
