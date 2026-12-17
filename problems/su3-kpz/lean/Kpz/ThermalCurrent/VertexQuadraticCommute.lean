import Kpz.ThermalCurrent.VertexQuadraticLink

/-!
# Symmetry of successive Cartan projections

On the highest line either order contracts against two copies of the
same adjoint vector. The subspace where the two orders agree is stable
under every spin generator and therefore equals the entire domain.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Casimir
open Reduction PairSpectrum

namespace ShortRoot

variable {Z Z' Z'' : Stage G} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}

open scoped ComplexOrder

namespace Stage.Link

variable (C : Link B t Z Z') (D : Link B t Z' Z'')

def symmetric : Submodule ℂ (One Z''.n) where
  carrier := {X | ∀ a b, C.down a * D.down b * X = C.down b * D.down a * X}
  zero_mem' _ _ := by rw [Matrix.mul_zero,Matrix.mul_zero]
  add_mem' := by
    intro X Y hX hY a b
    rw [Matrix.mul_add,Matrix.mul_add,hX,hY]
  smul_mem' := by
    intro c X hX a b
    rw [Matrix.mul_smul,Matrix.mul_smul,hX]

lemma two_step (a b i : Fin N) :
    C.down a * D.down b * Z''.A.T i =
      ((∑ c, B.T i b c • (C.down a * D.down c)) +
       (∑ c, B.T i a c • (C.down c * D.down b))) +
       Z.A.T i * (C.down a * D.down b) := by
  rw [Matrix.mul_assoc,D.step,Matrix.mul_add,← Matrix.mul_assoc,C.step,
    Matrix.add_mul,Matrix.mul_assoc (Z.A.T _),Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,add_assoc]

theorem symmetric_all : C.symmetric D = ⊤ := by
  have hs (i : Fin N) (X : One Z''.n) (hX : X ∈ C.symmetric D) :
      Z''.A.T i * X ∈ C.symmetric D := by
    intro a b
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.two_step D,C.two_step D]
    simp only [Matrix.add_mul,Matrix.sum_mul,Matrix.smul_mul,
      Matrix.mul_assoc (Z.A.T i)]
    rw [hX a b,add_comm (∑ c, B.T i b c • (C.down a * D.down c * X))]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
    · exact sum_congr rfl fun c _ => by rw [hX c b]
    exact sum_congr rfl fun c _ => by rw [hX a c]
  have ht : Z''.v * Z''.vᴴ ∈ C.symmetric D := by
    intro a b
    simp only [← Matrix.mul_assoc _ Z''.v Z''.vᴴ,Matrix.mul_assoc _ (D.down _) Z''.v,
      D.down_top,Matrix.mul_smul,C.down_top,smul_comm (t b ())]
  exact matrix_bimodule_top (fun A _ hm => stable_spin_left hs hm A)
    (fun B X hX a b => by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hX a b])
    ht (fun h => Z''.ne (Matrix.self_mul_conjTranspose_eq_zero.mp h))

theorem commute (a b : Fin N) : C.down a * D.down b = C.down b * D.down a := by
  have h : (1 : One Z''.n) ∈ C.symmetric D := by rw [C.symmetric_all]; exact Submodule.mem_top
  simpa only [Matrix.mul_one] using h a b

theorem raise_commute (hb : IsAdjoint B) (a b : Fin N) :
    (D.transition hb).E a * (C.transition hb).E b =
    (D.transition hb).E b * (C.transition hb).E a := by
  simpa only [transition,conjTranspose_mul] using congrArg Matrix.conjTranspose (C.commute D b a)

end Stage.Link
end ShortRoot
end Kpz.ThermalCurrent
