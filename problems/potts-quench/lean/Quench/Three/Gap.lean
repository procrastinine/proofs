module

public import Quench.Three.Doublet
public import Quench.Potts.Rectangles.FirstLimit

/-!
# The exact first gap of the three-state Hamiltonian on all large rings
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral

variable {n : ℕ}

theorem first_limit : Tendsto (firstRate Colour ell) atTop (𝓝 (2*π/15)) :=
  isolated.first_limit calibrated bounded_heat doublet (by decide) (by decide)

/-- The first gap in units of velocity divided by ring length. -/
theorem scaled_gap :
    Tendsto (fun n : ℕ => n * ((ringFirst Colour n - (ringVacuum Colour n).energy) / velocity ell))
      atTop (𝓝 (4*π/15)) := by
  have h := first_limit.add vacuum_limit
  rw [show 2*π/15+2*π/15 = 4*π/15 by ring] at h
  refine h.congr fun n => ?_
  rw [firstRate,calibrated.rate_eq,(ringVacuum Colour n).line_energy]
  ring

/-- Both energies are eigenvalues of the lattice Hamiltonian. -/
theorem gap :
    Tendsto (fun n : ℕ => n * (ringFirst Colour n - (ringVacuum Colour n).energy))
      atTop (𝓝 (2*π*√3/5)) := by
  have h := scaled_gap.mul_const (velocity ell)
  rw [show 4*π/15 * velocity ell = 2*π*√3/5 by rw [speed];ring] at h
  exact h.congr (fun n => by
    rw [mul_assoc,div_mul_cancel₀ _ (velocity_pos ell_pos.le ell_upper).ne'])

theorem first_below {d : ℝ} (hd : 2*π/15 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine Colour (finRotate n), L.energy = ringFirst Colour n →
      n * L.rate normalization < d := by
  filter_upwards [first_limit.eventually (gt_mem_nhds hd)] with n hn
  intro L he
  rw [calibrated.rate_eq,he]
  exact hn

theorem spin_gap (hn : 0 < n) {ζ : ℂ} (hz : ζ^3 = 1) (hne : ζ ≠ 1) :
    ∃ L : Level n, L.energy = ringFirst Colour n ∧ L.momentum = 0 ∧ L.charge = ζ ∧
      (ringVacuum Colour n).uniformSpin (characterSpin 3 ζ) ⬝ᵥ L.v ≠ 0 := by
  obtain ⟨L,hL,hl,hc,hm,ho⟩ := first_of_charge (ringVacuum Colour n) hn hz hne
  exact ⟨L,(L.first_energy hL hl).symm,hm,hc,ho⟩

end Quench.Potts.Three
end
