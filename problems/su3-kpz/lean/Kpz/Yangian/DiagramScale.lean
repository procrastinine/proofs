import Kpz.Yangian.DiagramAxes
import Kpz.Yangian.DiagramClassicalRoots

/-!
# Unit axes from the simple path

Reverse the order of the orthogonal axes to obtain decreasing
highest weights, and divide by their common length to recover the
usual orthonormal coordinates.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

variable {p q k l : K} {u w : I → ℝ}

variable {x y : ℕ → K} {m n a₀ b₀ : ℕ}

namespace ClassicalPath

variable {r : ℝ} (P : D.ClassicalPath p x n r)

open Kpz.ThermalRegister.Casimir

def directions (D : SimpleRoots R K) (p : K) (x : ℕ → K) (n : ℕ) (δ : ℝ) :
    Fin (n+1) → I → ℝ :=
  fun i => δ⁻¹ • axis D p x (δ^2) (n-i.val)

variable {δ : ℝ}

theorem axes (h : D.ClassicalPath p x n (δ^2)) (hδ : 0 < δ)
    (hf : FullRank R.rootWeight) : Axes (directions D p x n δ) := by
  constructor
  · intro z hz
    refine h.total hf _ fun a ha => ?_
    have he := hz ⟨n-a,by omega⟩
    simp only [directions,show n-(n-a)=a by omega,dotProduct_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hδ.ne')
  intro i j
  rw [directions,directions,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    h.orthogonal _ _ (Nat.sub_le _ _) (Nat.sub_le _ _)]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
    field_simp
  rw [ite_eq_right he,ite_eq_right (show n-i.val ≠ n-j.val by omega),mul_zero,mul_zero]

def direction (n a : ℕ) : Fin (n+1) := ⟨n-a,by omega⟩

lemma chart_axis (A : Axes (directions D p x n δ)) (hδ : 0 < δ)
    (a : ℕ) (ha : a ≤ n) :
    Axes.chart (directions D p x n δ) (axis D p x (δ^2) a) = Pi.single (direction n a) δ := by
  have he : axis D p x (δ^2) a = δ • directions D p x n δ (direction n a) := by
    simp only [directions,direction,show n-(n-a)=a by omega,smul_inv_smul₀ hδ.ne']
  rw [he,map_smul,A.unit]
  funext i
  simp [Pi.single_apply]

end ClassicalPath

end Kpz.Yangian.SimpleRoots

