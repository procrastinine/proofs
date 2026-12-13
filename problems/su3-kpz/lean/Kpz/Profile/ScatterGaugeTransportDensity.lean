import Kpz.Profile.ScatterGaugeAngular
import Kpz.Profile.ScatterGaugeJacobian

/-!
# Effect of a shear on the temporal density

An infinitesimal shear replaces a fifth-power tail by a fourth-power
tail. This is the decay needed for the spatial error of the remaining
signed marks.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

namespace Shear

def pull (C : Cutoff) (d : ℕ) (s : ℝ) (p : Place) :=
  shape C d (move s p).1 (move s p).2 / den s p^2

lemma pull_zero (C : Cutoff) (d : ℕ) (p : Place) : pull C d 0 p = shape C d p.1 p.2 := by
  simp [pull,move,den]

lemma pull_eq (C : Cutoff) (s : ℝ) {p : Place} (hp : p ∈ upper) :
    pull C d s p =
      2*(p.2+s*square p)*p.1^2/(π*d*square p^3) *
      ((4*den s p/p.1 - 3*p.1/square p)*deriv C.c (p.1/den s p) +
        deriv (deriv C.c) (p.1/den s p)) / den s p^2 := by
  have hh : 0 < p.1 := hp
  have hw : 0 < square p := denominator_pos hh p.2
  have h := den_pos s hp
  have hr : 0 < (move s p).1 := move_mem s hp
  have he : Cell.denominator (move s p).1 (move s p).2 = square p/den s p := square_move s hp
  rw [pull,unit_shape C hr,he]
  simp only [move]
  field_simp

def compactPoint (s : ℝ) (p : Place) : Angular.Coordinates :=
  (s*(1+|p.2|),p.1,direction 1 p.2)

lemma compact_scale (s : ℝ) (p : Place) : Angular.scale (compactPoint s p) = den s p := by
  have h : 0 < 1+|p.2| := by positivity
  simp only [Angular.scale,compactPoint,direction,den]
  field_simp
  ring

lemma compact_norm (s : ℝ) (p : Place) :
    Angular.normSquare (compactPoint s p) = square p/(1+|p.2|)^2 := by
  have h : 0 < 1+|p.2| := by positivity
  simp only [Angular.normSquare,compactPoint,direction,square]
  field_simp

lemma compact_density (C : Cutoff) (s : ℝ) {p : Place} (hp : p ∈ upper) :
    Angular.density C d (compactPoint s p) = (1+|p.2|)^5*pull C d s p := by
  have hh : 0 < p.1 := hp
  have hw : 0 < square p := denominator_pos hh p.2
  have h := den_pos s hp
  have hw' : 0 < 1+|p.2| := by positivity
  rw [pull_eq C s hp]
  simp only [Angular.density,compact_norm,compact_scale]
  simp only [compactPoint,direction]
  field_simp

theorem pull_bound (C : Cutoff) (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (p : Place), p.1 ∈ Icc (1/4:ℝ) 4 → ∀ s : ℝ,
      |s| *(1+|p.2|) ≤ 1/4 →
      |pull C d s p - shape C d p.1 p.2| ≤ B*|s|/(1+|p.2|)^4 := by
  obtain ⟨B,hB,h⟩ := Angular.derivative_bound C d
  refine ⟨B,hB,?_⟩
  intro p hy s hs
  have hp : p ∈ upper := show 0 < p.1 by linarith [hy.1]
  have hz := direction_mem zero_lt_one p.2
  have ht : |s*(1+|p.2|)| ≤ 1/4 := by rwa [abs_mul,abs_of_pos (by positivity : 0 < 1+|p.2|)]
  have he := h p.1 hy _ hz _ ht
  have h₀ : (0,p.1,direction 1 p.2) = compactPoint 0 p := by simp [compactPoint]
  rw [h₀,compact_density C 0 hp,pull_zero,← show compactPoint s p =
    (s*(1+|p.2|),p.1,direction 1 p.2) from rfl,compact_density C s hp,
    ←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (1+|p.2|)^5),abs_mul,
    abs_of_pos (by positivity : 0 < 1+|p.2|)] at he
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+|p.2|)
  convert he using 1 <;> ring

end Shear
end Kpz.Profile.Gauge
