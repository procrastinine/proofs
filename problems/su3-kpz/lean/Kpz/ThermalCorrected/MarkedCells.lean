import Kpz.ThermalCorrected.ClusterMoment
import Kpz.ThermalCorrected.GroupedMean

/-!
# Grouping cells around an observed bond

Retain a cell containing the observed site, one whole cell on its
left and two on its right. The resulting interval contains the bond
and a full guard cell on each side, even if the bond crosses the last
edge of the distinguished cell. Joining any further cells by differences
then changes only the two outer boundaries.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m n : ℕ} {q r : ℝ}

variable {L : Law}

abbrev Spot (m : ℕ) := (w : Cell m) × Fin (Cell.size w)
abbrev Core (m : ℕ) := Cell m × Spot m × Cell m × Cell m
abbrev Margin (m : ℕ) := Core m × List (Cell m) × List (Cell m)

namespace Core

def cells (x : Core m) : List (Cell m) := [x.1,x.2.1.1,x.2.2.1,x.2.2.2]
def size (x : Core m) := duration Cell.size (cells x)
def mass (L : Law) (x : Core m) := weight (Cell.prob L) (cells x)
def site (x : Core m) := Cell.size x.1 + x.2.1.2.val

lemma left (x : Core m) : m+1 ≤ site x :=
  (Cell.lower x.1).trans (Nat.le_add_right _ _)

lemma right (x : Core m) : site x + 2 + (2*m+1) ≤ size x := by
  have h₁ := x.2.1.2.isLt
  have h₂ := Cell.lower x.2.2.1
  have h₃ := Cell.lower x.2.2.2
  simp only [site,size,duration,cells,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  omega

lemma lower (x : Core m) : m+1 ≤ size x := (left x).trans (by have := right x;omega)

lemma positive (L : Law) (x : Core m) : 0 ≤ mass L x :=
  weight_nonneg (fun i => (Cell.positive L i).le) _

end Core

namespace Margin

def cells (x : Margin m) := x.2.1 ++ Core.cells x.1 ++ x.2.2
def widths (x : Margin m) := x.2.1.map Cell.size ++ Core.size x.1 :: x.2.2.map Cell.size
def size (x : Margin m) := duration Cell.size (cells x)
def mass (L : Law) (x : Margin m) := weight (Cell.prob L) (cells x)
def site (x : Margin m) := duration Cell.size x.2.1 + Core.site x.1
def links (x : Margin m) := x.2.1.length + x.2.2.length

lemma size_eq (x : Margin m) : size x =
    duration Cell.size x.2.1 + Core.size x.1 + duration Cell.size x.2.2 := by
  simp [size,duration,cells,Core.size,add_assoc]

lemma mass_eq (L : Law) (x : Margin m) : mass L x =
    weight (Cell.prob L) x.2.1 * Core.mass L x.1 * weight (Cell.prob L) x.2.2 := by
  simp [mass,weight,cells,Core.mass,mul_assoc]

lemma positive (L : Law) (x : Margin m) : 0 ≤ mass L x :=
  weight_nonneg (fun i => (Cell.positive L i).le) _

lemma left (x : Margin m) : m+1 ≤ site x :=
  (Core.left x.1).trans (Nat.le_add_left _ _)

lemma right (x : Margin m) : site x + 2 + (2*m+1) ≤ size x := by
  have := Core.right x.1
  rw [size_eq,site]
  omega

lemma lower (x : Margin m) : m+1 ≤ size x := (left x).trans (by have := right x;omega)

lemma length (x : Margin m) : (widths x).length = links x + 1 := by
  simp [widths,links,add_assoc]

lemma width_sum (x : Margin m) : (widths x).sum = size x := by
  simp [size_eq,widths,duration,add_assoc]

lemma width_lower (x : Margin m) : ∀ j ∈ widths x, m+1 ≤ j := by
  intro j hj
  simp only [widths,List.mem_append,List.mem_map,List.mem_cons] at hj
  rcases hj with ⟨u,_,rfl⟩|rfl|⟨u,_,rfl⟩
  · exact Cell.lower u
  · exact Core.lower _
  · exact Cell.lower u

end Margin

end Kpz.ThermalTransport.FiniteRow.Renewal

