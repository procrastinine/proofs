import Kpz.ThermalState.MarkMoment

/-!
# Locating the complete blocks of a bond in a finite renewal

Removing any independent block disjoint from a local insertion should
leave its value unchanged. Under this condition the free interval
average is a double convolution. The outside intervals contribute
only their scalar renewal masses.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

/-- The insertion sees exactly the blocks that meet both consecutive
sites under observation. The argument l counts sites before them. -/
structure SeesBond (G : ℕ → List ℕ → ℂ) : Prop where
  before : ∀ l j js, j < l → l+2 ≤ span (j::js) 0 → G l (j::js) = G (l-j-1) js
  single : ∀ i j js, G i ((i+j+1)::js) = G i [i+j+1]
  crossing : ∀ i j js, G i (i::j::js) = G i [i,j]

def Mark.eval (G : ℕ → List ℕ → ℂ) : Mark → ℂ
  | .inl (i,j) => G i [i+j+1]
  | .inr (i,j) => G i [i,j]

namespace Law
variable (L : Law) {G : ℕ → List ℕ → ℂ}

/-- Weighted contribution with only the list length constrained. -/
def allPieces (G : ℕ → List ℕ → ℂ) (l n : ℕ) :=
  ∑ js ∈ pieces n, (L.product js:ℂ) * G l js

def entry (G : ℕ → List ℕ → ℂ) (l j m : ℕ) :=
  ∑ js ∈ pieces m, (L.product (j::js):ℂ) * G l (j::js)

theorem first_block (G : ℕ → List ℕ → ℂ) (l n : ℕ) :
    L.allPieces G l (n+1) = ∑ j ∈ range (n+1), L.entry G l j (n-j) :=
  sum_pieces (fun js => (L.product js:ℂ) * G l js) n

theorem first_before (hG : SeesBond G) {l j : ℕ} (hj : j < l) (r : ℕ) :
    L.entry G l j (l+r+1-j) =
      (L.w j:ℂ) * L.allPieces G (l-j-1) (l-j-1+r+2) := by
  rw [entry, allPieces, Finset.mul_sum, show l-j-1+r+2 = l+r+1-j by omega]
  refine sum_congr rfl fun js hjs => ?_
  have he := (mem_pieces _ _).mp hjs
  rw [hG.before _ _ _ hj (by rw [span, he]; omega),
    L.product_cons, Complex.ofReal_mul, mul_assoc]

theorem first_single (hG : SeesBond G) (i j m : ℕ) :
    L.entry G i (i+j+1) m = (L.w (i+j+1):ℂ) * G i [i+j+1] * (L.u m:ℂ) := by
  rw [entry, ← L.product_mass, Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl fun js _ => ?_
  rw [hG.single, L.product_cons, Complex.ofReal_mul]; ring

theorem first_crossing (hG : SeesBond G) (i r : ℕ) :
    L.entry G i i (r+1) = ∑ j ∈ range (r+1),
      ((L.w i * L.w j:ℝ):ℂ) * G i [i,j] * (L.u (r-j):ℂ) := by
  rw [entry, sum_pieces]
  refine sum_congr rfl fun j _ => ?_
  rw [← L.product_mass, Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl fun js _ => ?_
  rw [hG.crossing, L.product_cons, L.product_cons, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_mul]; ring

/-- Combine the two mark types at fixed margins. -/
def both (G : ℕ → List ℕ → ℂ) (i j : ℕ) :=
  (L.w (i+j+1):ℂ) * G i [i+j+1] + ((L.w i * L.w j:ℝ):ℂ) * G i [i,j]

def atFirst (G : ℕ → List ℕ → ℂ) (i r : ℕ) :=
  ∑ j ∈ range (r+1), L.both G i j * (L.u (r-j):ℂ)

theorem reached (hG : SeesBond G) (l r : ℕ) :
    (∑ j ∈ range (r+2), L.entry G l (l+j) (l+r+1-(l+j))) = L.atFirst G l r := by
  rw [sum_range_succ', Nat.add_zero l, show l+r+1-l = r+1 by omega, L.first_crossing hG]
  simp only [atFirst, both, add_mul, sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [show l+(j+1) = l+j+1 by omega, show l+r+1-(l+j+1) = r-j by omega,
    L.first_single hG]

theorem outer_first (hG : SeesBond G) (l r : ℕ) :
    L.allPieces G l (l+r+2) = L.atFirst G l r +
      ∑ j ∈ range l, (L.w j:ℂ) * L.allPieces G (l-j-1) (l-j-1+r+2) := by
  rw [first_block, show l+r+1+1 = l+(r+2) by omega, sum_range_add, L.reached hG, add_comm]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => L.first_before hG (mem_range.mp hj) r)

theorem convolution_bond (hG : SeesBond G) (l r : ℕ) :
    L.allPieces G l (l+r+2) =
      ∑ i ∈ range (l+1), (L.u (l-i):ℂ) * L.atFirst G i r :=
  L.solution (f := fun i => L.allPieces G i (i+r+2)) (g := fun i => L.atFirst G i r)
    (fun i => L.outer_first hG i r) l

end Law
end Kpz.ThermalState.Block
