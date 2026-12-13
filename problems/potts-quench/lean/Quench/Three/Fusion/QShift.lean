module

public import Quench.Three.Fusion.QAnalytic

/-!
# The shifted product of the crossed factors

The product identity holds on the imaginary axis by reflection.
Holomorphic uniqueness extends it to the full common strip.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion

def window (r : ℝ) := {z : ℂ | |z.re| < r}

theorem window_open (r : ℝ) : IsOpen (window r) :=
  isOpen_lt Complex.continuous_re.abs continuous_const

theorem window_connected (r : ℝ) : IsPreconnected (window r) := by
  have h : window r = Complex.reCLM.toLinearMap ⁻¹' Set.Ioo (-r) r := by
    ext t
    change |t.re| < r ↔ -r < t.re ∧ t.re < r
    exact abs_lt
  rw [h]
  exact ((convex_Ioo (-r) r).linear_preimage Complex.reCLM.toLinearMap).isPreconnected

theorem window_unique {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z : ℂ, |z.re| < r → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, |z.re| < r → DifferentiableAt ℂ g z)
    (he : ∀ z : ℂ, z.re = 0 → f z = g z) :
    Set.EqOn f g (window r) := by
  have hf' : DifferentiableOn ℂ f (window r) := fun _ h => (hf _ h).differentiableWithinAt
  have hg' : DifferentiableOn ℂ g (window r) := fun _ h => (hg _ h).differentiableWithinAt
  have h : (0 : ℂ) ∈ window r := by simpa [window] using hr
  have hf'' := hf'.analyticOnNhd (window_open r)
  have hg'' := hg'.analyticOnNhd (window_open r)
  exact hf''.eqOn_of_preconnected_of_eventuallyEq hg'' (window_connected r) h
    (germ_on_line rfl (hf'' _ h) (hg'' _ h) he)

variable (β : Bulk ell) {t : ℂ}

theorem Q_axis (h : t.re = 0) :
    Q β (t-1/2) * Q β (t+1/2) = (normW t+1)^2 := by
  have he := P_shift β h
  have hn : (normW t-1)^2 ≠ 0 := he ▸ mul_ne_zero (P_ne β _) (P_ne β _)
  rw [Q_central β (by simp [strip,h]), Q_central β (by simp [strip,h]), div_mul_div_comm,
    ← mul_pow, normW_product, mul_pow, he, mul_div_cancel_left₀ _ hn]

theorem Q_shift (h : |t.re| < 2) :
    Q β (t-1/2) * Q β (t+1/2) = (normW t+1)^2 := by
  refine window_unique (f := fun z => Q β (z-1/2) * Q β (z+1/2))
    (g := fun z => (normW z+1)^2) (by norm_num : (0:ℝ)<2) ?_ ?_ (fun _ => Q_axis β) h
  · intro z hz
    have hh := abs_lt.mp hz
    have hm : |(z-1/2).re| ≤ 5/2 := by simp [abs_le]; constructor <;> linarith
    have hp : |(z+1/2).re| ≤ 5/2 := by simp [abs_le]; constructor <;> linarith
    exact ((Q_diff β hm).comp z (f := fun z => z-1/2) (by fun_prop)).mul
      ((Q_diff β hp).comp z (f := fun z => z+1/2) (by fun_prop))
  exact fun z _ => ((normW_diff z).add_const _).pow _

end Quench.Potts.Three.Spectral
end
