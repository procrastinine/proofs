module

public import Quench.Waves.Coordinates

/-!
# Scattering and dispersion from the Cayley transform
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology Real
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
variable {γ c x y : ℝ} {u : Fin n → ℝ}

namespace Momentum

def cayley (x : ℝ) := (1 + (x:ℂ)*Complex.I) / (1 - (x:ℂ)*Complex.I)

private theorem den (x : ℝ) : 1 - (x:ℂ)*Complex.I ≠ 0 :=
  fun h => by simpa using congrArg Complex.re h

private theorem num (x : ℝ) : 1 + (x:ℂ)*Complex.I ≠ 0 :=
  fun h => by simpa using congrArg Complex.re h

theorem circle_angle (γ a x : ℝ) :
    circle (phaseAngle γ a x) = cayley (tangent γ a x) := by
  rw [tangent_angle,circle]
  generalize tangent γ a x = v
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have he : 2 * (π:ℂ) * ↑(arctan v / π) * Complex.I =
      (arctan v : ℂ)*Complex.I - (-(arctan v : ℂ))*Complex.I := by
    push_cast
    field_simp
    ring
  have hs : (sin (arctan v):ℂ) = v * (cos (arctan v):ℂ) := by
    rw [sin_arctan,cos_arctan]
    push_cast
    ring
  have hc : (cos (arctan v):ℂ) ≠ 0 := by exact_mod_cast (cos_arctan_pos v).ne'
  rw [he,Complex.exp_sub,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    ← Complex.ofReal_cos,← Complex.ofReal_sin,hs,cayley]
  rw [show (cos (arctan v):ℂ) + v * (cos (arctan v):ℂ) * Complex.I =
      (cos (arctan v):ℂ) * (1 + v * Complex.I) by ring,
    show (cos (arctan v):ℂ) + -(v * (cos (arctan v):ℂ)) * Complex.I =
      (cos (arctan v):ℂ) * (1 - v * Complex.I) by ring,
    mul_div_mul_left _ _ hc]

private theorem cayley_contact (a b w d : ℝ)
    (h : w * (1 + d - (1-d)*a*b) = d*(b-a)) :
    1 + cayley a * cayley b + 2*d*cayley b +
    -cayley w * (1 + cayley a * cayley b + 2*d*cayley a) = 0 := by
  unfold cayley
  have hd (x : ℝ) : 1 - Complex.I * (x:ℂ) ≠ 0 := by rw [mul_comm]; exact den x
  field_simp [den,hd]
  apply Complex.ext <;> simp
  · ring
  linear_combination -4*h

private theorem cayley_energy (v d : ℝ) :
    2*(d:ℂ) + cayley v + (cayley v)⁻¹ =
      ↑(2 * (1 + d - (1-d)*v*v) / (1+v^2) : ℝ) := by
  have hd : (1:ℂ) + (v:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 0 < 1 + v^2 by positivity).ne'
  unfold cayley
  push_cast
  field_simp [den,num,hd]
  apply Complex.ext <;> simp [pow_two] <;> ring_nf
  simp

theorem waves_contact (hg : 0 ≤ γ) (he : γ ≤ π/2) (x y : ℝ) :
    1 + circle (phaseAngle γ (1/2) x) * circle (phaseAngle γ (1/2) y) +
      2*cos γ*circle (phaseAngle γ (1/2) y) +
    -circle (phaseAngle γ 1 (y-x)) *
      (1 + circle (phaseAngle γ (1/2) x) * circle (phaseAngle γ (1/2) y) +
      2*cos γ*circle (phaseAngle γ (1/2) x)) = 0 := by
  simp only [circle_angle]
  exact cayley_contact _ _ _ _ (contact hg he x y)

theorem waves_energy (hg : 0 ≤ γ) (he : γ ≤ π/2) (u : Fin n → ℝ) :
    (waves γ u).energy (cos γ) =
      ↑(2*π*scaledSin γ 1 * ∑ j, phaseDensity γ (1/2) (u j)) := by
  rw [mul_sum,Complex.ofReal_sum,Packet.energy]
  refine sum_congr rfl fun j _ => ?_
  simp only [waves,circle_angle,cayley_energy,energy hg he]

end Momentum

theorem waves_law (hg : 0 ≤ γ) (he : γ ≤ π/2)
    (hu : ∀ i, ray γ u (u i) = quantum i + c) :
    (waves γ u).Law (cos γ) (seamPhase c 0) :=
  ⟨fun _ => circle_ne _,fun i j _ => waves_reciprocal _ _ i j,
    fun i j _ => Momentum.waves_contact hg he (u i) (u j),fun i => waves_around i (hu i)⟩

/-- Coordinate equation for every real solution, whether or not its wave is zero. -/
theorem wave_equation [NeZero n] (hg : 0 ≤ γ) (he : γ ≤ π/2)
    (hu : ∀ i, ray γ u (u i) = quantum i + c) :
    B n γ c *ᵥ (waves γ u).wave =
      (↑(2*π*scaledSin γ 1 * ∑ j, phaseDensity γ (1/2) (u j)) : ℂ) • (waves γ u).wave := by
  rw [← Momentum.waves_energy hg he]
  exact (waves_law hg he hu).critical

def coordinate (n : ℕ) (p : ℝ × ℝ) := (waves p.1 (roots n p)).wave

theorem coordinate_equation (n : ℕ) [NeZero n] {p : ℝ × ℝ} (hp : p ∈ region) :
    B n p.1 p.2 *ᵥ coordinate n p = (candidate n p : ℂ) • coordinate n p :=
  wave_equation hp.1.1 hp.1.2 (roots_good n hp).root

end Quench.Bethe
end
