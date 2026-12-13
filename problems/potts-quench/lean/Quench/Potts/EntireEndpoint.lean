module

public import Quench.Potts.EntireRow

/-!
# Energy as the derivative of the entire eigenvalue

The real-axis calculation for the colour matrices identifies the
complex derivative by uniqueness.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.RowLine

open Real Matrix
variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
variable {s : Equiv.Perm J} {l : ℝ} (L : RowLine C s)

/-- Real coefficient with the normalization of the entire row. -/
def initial (l : ℝ) :=
  -(2 * (Fintype.card J:ℝ)) * slopeCost l +
    clock l * (2 * Fintype.card J - L.energy)

theorem entire_real_deriv (hl : 0 ≤ l) (hl' : l < π/2) :
    HasDerivAt (fun x : ℝ => L.entireValue l x) (L.initial l : ℂ) 0 := by
  have hdr : HasDerivAt (fun r : ℝ => L.value (transfer C s (r : ℂ)))
      ((2 * Fintype.card J : ℂ) - (L.energy : ℂ)) (angle l 0) := by
    rw [L.energy_ofReal, show angle l 0 = 0 by simp [angle]]
    exact L.energy_deriv
  have hd := hdr.scomp 0 (angle_deriv hl hl')
  have ha : HasDerivAt (fun z : ℂ => amplitude l (1-z)) (-(slopeCost l:ℂ)) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact amplitude_deriv hl hl'
  have hp := ((ha.comp_ofReal.pow (2*Fintype.card J)).mul hd)
  have h₀ : angle l 0 = 0 := by simp [angle]
  simp only [Pi.pow_apply, Function.comp_apply, Complex.ofReal_zero, sub_zero, amplitude_one hl hl', one_pow,
    mul_one, h₀, L.transfer_zero, one_mul, Complex.real_smul] at hp
  convert hp.congr_of_eventuallyEq (f₁ := fun x : ℝ => L.entireValue l x) ?_ using 1
  · unfold initial
    push_cast
    ring
  filter_upwards [Icc_mem_nhds (by norm_num : -(1/2 : ℝ) < 0) (by norm_num : (0:ℝ) < 1/2)]
    with x hx
  rw [L.entire_eq hl hl' (z := (x:ℂ)) (Inversion.strip_mem.mpr ⟨hx.1,hx.2⟩), Inversion.weight_real]
  rfl

theorem entire_deriv (hl : 0 ≤ l) (hl' : l < π/2) :
    HasDerivAt (L.entireValue l) (L.initial l : ℂ) 0 := by
  have h := (L.entire_diff l ((0:ℝ):ℂ)).hasDerivAt
  have he := h.comp_ofReal.unique (L.entire_real_deriv hl hl')
  rw [he, Complex.ofReal_zero] at h
  exact h

end Quench.Potts.RowLine
end
