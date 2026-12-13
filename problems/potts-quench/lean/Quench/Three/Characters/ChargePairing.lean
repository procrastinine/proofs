module

public import Quench.Three.Characters.CycleBasis

/-!
# Equality of the two nontrivial colour traces at finite size

The overlap matrix with the colour-inverted basis is doubly stochastic
after taking squared moduli. Its support fixes energy and momentum and
pairs the two nonidentity characters.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Spectral
open scoped Classical Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
    {S : ∀ i, RowSpectrum Colour (N i)}

open Matrix

local notation "X" => (Fin n → Colour)

namespace CycleBasis

variable (R : CycleBasis n)

def coupling (i j : X) : ℂ :=
  (‖star (R.line i).v ⬝ᵥ flipVector (R.line j).v‖^2 : ℝ)

theorem coupling_sum (j : X) : ∑ i, R.coupling i j = 1 := by
  unfold coupling
  rw [← Complex.ofReal_sum,R.unit.parseval]
  have h := Equiv.sum_comp (Equiv.neg X) (fun x => ‖(R.line j).v x‖^2)
  exact (congrArg Complex.ofReal (h.trans (R.unit.unit_norm j))).trans Complex.ofReal_one

theorem coupling_swap (i j : X) : R.coupling i j = R.coupling j i := by
  have h : star (R.line i).v ⬝ᵥ flipVector (R.line j).v =
      star (star (R.line j).v ⬝ᵥ flipVector (R.line i).v) := by
    rw [dotProduct,dotProduct,star_sum]
    refine Fintype.sum_equiv (Equiv.neg X) _ _ fun a => ?_
    simp [flipVector,mul_comm]
  rw [coupling,coupling,h,norm_star]

theorem preserve (g h : X → ℂ)
    (hs : ∀ i j, star (R.line i).v ⬝ᵥ flipVector (R.line j).v ≠ 0 → g i = h j) :
    ∑ i, g i = ∑ j, h j := by
  have he (i : X) : ∑ j, R.coupling i j = 1 :=
    (sum_congr rfl fun j _ => R.coupling_swap i j).trans (R.coupling_sum i)
  calc
    _ = ∑ i, ∑ j, R.coupling i j * g i := by simp_rw [← sum_mul,he,one_mul]
    _ = ∑ i, ∑ j, R.coupling i j * h j := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h₀ : star (R.line i).v ⬝ᵥ flipVector (R.line j).v = 0
      · simp [coupling,h₀]
      rw [hs _ _ h₀]
    _ = _ := by rw [sum_comm];simp_rw [← sum_mul,coupling_sum,one_mul]

def select (ζ : ℂ) (i : X) : ℂ := if (R.level i).charge = ζ then 1 else 0

theorem paired (ζ : ℂ) (F : ℝ → ℝ → ℂ) :
    ∑ i, R.select ζ i * F (R.scaled normalization i) (n * (R.line i).momentum) =
    ∑ i, (if (R.level i).charge^2 = ζ then (1:ℂ) else 0) *
        F (R.scaled normalization i) (n * (R.line i).momentum) := by
  apply R.preserve
  intro i j ho
  have he := (R.line i).overlap_energy (flip_energy (R.line j)) ho
  rw [select,flip_charge (R.level i) (R.level j) ho,flip_momentum _ _ ho,
    RowSpectrum.scaled,RowSpectrum.scaled,calibrated.rate_eq,calibrated.rate_eq,he]

def charged (i : X) : ℂ := if (R.level i).Neutral then 0 else 1/2

theorem split (ζ : ℂ) (hz : ζ^3 = 1) (hne : ζ ≠ 1) (i : X) :
    R.select ζ i + (if (R.level i).charge^2 = ζ then 1 else 0) = 2 * R.charged i := by
  let L := R.level i
  change (if L.charge = ζ then (1:ℂ) else 0) + (if L.charge^2 = ζ then 1 else 0) =
    2 * (if L.Neutral then (0:ℂ) else 1/2)
  by_cases h : L.Neutral
  · simp [h,show L.charge = 1 from h,hne.symm]
  have hsum : ζ + ζ^2 = -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hz
  have he := L.charged_sum h
  have halt : (L.charge - ζ)*(L.charge^2-ζ) = 0 := by
    linear_combination L.charge_cube - ζ * he + hsum
  have h₁ : L.charge^2 ≠ L.charge := by
    have hc : L.charge ≠ 0 := fun hc => by simpa [hc] using L.charge_cube
    intro hx
    exact h (mul_left_cancel₀ hc (by rw [← sq,hx,mul_one]))
  rcases mul_eq_zero.mp halt with ha|ha
  · rw [← sub_eq_zero.mp ha]
    norm_num [h,h₁]
  rw [← sub_eq_zero.mp ha]
  norm_num [h,h₁.symm]

theorem equal_halves {ζ : ℂ} (hz : ζ^3 = 1) (hne : ζ ≠ 1) :
    ringMoment R.toRowSpectrum (R.select ζ) = ringMoment R.toRowSpectrum R.charged := by
  funext k m u y
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [ringMoment,ringMoment,two_mul]
  conv_lhs => rhs; rw [R.paired ζ (modeMoment k m u y)]
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul,← mul_assoc,← R.split ζ hz hne i]

end CycleBasis

end Quench.Potts.Three.Modular
end
