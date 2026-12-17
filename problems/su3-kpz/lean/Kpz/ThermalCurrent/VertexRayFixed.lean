import Kpz.ThermalCurrent.VertexRayAxisC
import Kpz.ThermalCurrent.VertexRayCoordinatesC
import Kpz.ThermalCurrent.VertexRayOverlap

/-!
# Two blocks of zero coordinates in type C

On a single column the weight coordinates are ternary. A vector
of fixed weight therefore admits raising and lowering in the same
direction only if all the coordinates touched by the root are zero.
Levi highest vectors satisfy a second condition, annihilation by
differences within each block of zeros. These two properties suffice
for a multiplicity bound.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir Kpz.Yangian.Columns
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace SymplecticFrame

variable {i j a b : Fin n} {k l p : J} {y z : Matrix (Fin d) Unit ℂ}
    (D : SymplecticFrame U δ) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fundamental n δ r) x)

/-- The indices of the first block are those strictly below `r`. -/
def sameBlock (r : ℕ) (a b : Fin n) := (a.val < r ↔ b.val < r)

structure FixedColumn (U : RootBasis V (Fin n) J) (δ : ℝ) (r : ℕ)
    (η : Fin n → ℝ) (y : Matrix (Fin d) Unit ℂ) : Prop where
  ne : y ≠ 0
  eigen : ∀ t, U.H t * y = (η t : ℂ) • y
  killed : ∀ ⦃a b k⦄, a < b → η a = 0 → η b = 0 → sameBlock r a b →
    U.rootWeight k = Pi.single a δ - Pi.single b δ → U.E k * y = 0

def AllZeros (U : RootBasis V (Fin n) J) (δ : ℝ)
    (η : Fin n → ℝ) (y : Matrix (Fin d) Unit ℂ) : Prop :=
  ∀ ⦃a b k⦄, a < b → η a = 0 → η b = 0 →
    U.rootWeight k = Pi.single a δ - Pi.single b δ → U.E k * y = 0

lemma of_row {w : Matrix Unit (Fin d) ℂ}
    (hw : w ∈ U.leviHighest U.H U.E (fundamental n δ r) η) (hn : w ≠ 0) :
    FixedColumn U δ r η wᵀ := by
  refine ⟨fun he => hn (by simpa using congrArg Matrix.transpose he),fun t => ?_,?_⟩
  · simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_smul]
      using congrArg Matrix.transpose (hw.2 t)
  intro i j k _ _ _ hs hk
  have he : U.values (fundamental n δ r) k = 0 := by
    change fundamental n δ r ⬝ᵥ U.rootWeight k = 0
    rw [hk,dotProduct_sub,dotProduct_single,dotProduct_single]
    simp [fundamental,Columns.box,show i.val < r ↔ j.val < r from hs]
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero]
    using congrArg Matrix.transpose (hw.1 k he)

lemma FixedColumn.square (hy : FixedColumn U δ r η y) : U.HasWeight (y*yᴴ) η :=
  fun t => by rw [← Matrix.mul_assoc,hy.eigen,Matrix.smul_mul]

lemma FixedColumn.square_ne (hy : FixedColumn U δ r η y) : y*yᴴ ≠ 0 :=
  fun h => hy.ne (Matrix.self_mul_conjTranspose_eq_zero.mp h)

lemma square_action {M : One d} (hy : M*y ≠ 0) : M*(y*yᴴ) ≠ 0 := by
  intro h
  apply hy
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc M y,h,Matrix.zero_mul]

lemma FixedColumn.lower_zero (hy : FixedColumn U δ r η y) (H : RootFrame U ρ)
    (hz : U.rootWeight k ⬝ᵥ η = 0) (he : U.E k*y = 0) : U.F k*y = 0 := by
  have : Nonempty J := ⟨k⟩
  by_contra h
  exact square_action h ((StringWeight.dominant H hy.square hy.square_ne
    (by rw [← Matrix.mul_assoc,he,Matrix.zero_mul])).2 hz)

variable [NeZero n]

include D H hx

lemma simultaneous (hy : FixedColumn U δ r η y) (hz : FixedColumn U δ r η z)
    (he : U.E k * y ≠ 0) (hf : U.F k * z ≠ 0)
    (ht : U.rootWeight k a ≠ 0) : η a = 0 := by
  have hp := D.ternary H hx (StringWeight.step (U.adjoint_raise k) hy.square)
    (square_action he) a
  have hm := D.ternary H hx (hz.square.lower k) (square_action hf) a
  rw [Pi.add_apply] at hp
  rw [Pi.sub_apply] at hm
  have hd := D.pos
  have h₁ : -δ ≤ η a + U.rootWeight k a ∧ η a + U.rootWeight k a ≤ δ := by
    rcases hp with h|h|h <;> constructor <;> linarith
  have h₂ : -δ ≤ η a - U.rootWeight k a ∧ η a - U.rootWeight k a ≤ δ := by
    rcases hm with h|h|h <;> constructor <;> linarith
  rcases D.ternary H hx hy.square hy.square_ne a with h|h|h
  · exact (ht (by linarith)).elim
  · exact h
  exact (ht (by linarith)).elim

lemma long_zero (hy : FixedColumn U δ r η y) (ha : η a = 0)
    (hk : U.rootWeight k = Pi.single a δ + Pi.single a δ) : U.E k * y = 0 := by
  by_contra he
  have hp := D.ternary H hx (StringWeight.step (U.adjoint_raise k) hy.square)
    (square_action he) a
  rw [Pi.add_apply,hk,Pi.add_apply,Pi.single_eq_same,ha] at hp
  rcases hp with h|h|h <;> linarith [D.pos]

end SymplecticFrame
end Kpz.ThermalCurrent
