import Kpz.ThermalCurrent.VertexQuadraticAssembly
import Kpz.ThermalCurrent.VertexQuadraticConcave

/-!
# Monotonicity of the dimensions of the auxiliary summands

Multiplying by a highest vector of the adjoint representation and
projecting to the top component is injective. Its kernel is stable
under raising, and is orthogonal to the highest line. This gives the
dimension comparison without the Weyl dimension formula.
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

open Quadratic

open Branching

variable {L J : Type} [Fintype L] [Fintype J]
    {U : RootBasis V L J} {ρ θ ν τ : L → ℝ} {x : Matrix (Fin d) Unit ℂ}

open scoped ComplexOrder

namespace Transition

variable {n m : ℕ} {A : Rep G (Fin n)} {A' : Rep G (Fin m)} (D : Transition A A')

def product (v : Matrix (Fin N) Unit ℂ) := ∑ a, v a () • D.E a

lemma product_action (hb : IsAdjoint B) (v : Matrix (Fin N) Unit ℂ) (i : Fin N) :
    A'.T i * D.product v - D.product v * A.T i = D.product (B.T i * v) := by
  unfold IsAdjoint at hb
  simp only [product,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,
    Matrix.mul_smul,Matrix.smul_mul,← smul_sub,D.vector,Finset.smul_sum,smul_smul,
    Matrix.mul_apply,hb,Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [mul_comm (v b ())]

lemma product_lc (hb : IsAdjoint B) (v : Matrix (Fin N) Unit ℂ) (z : Fin N → ℂ) :
    A'.lc z * D.product v - D.product v * A.lc z = D.product (B.lc z * v) := by
  simp only [Rep.lc_apply,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,
    Matrix.mul_smul,Matrix.smul_mul,← smul_sub,D.product_action hb]
  simp only [product,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem comparison {hv : V.cT ≠ 0} {w : Matrix (Fin n) Unit ℂ} {η : L → ℝ}
    {w' : Matrix (Fin m) Unit ℂ} (hA : A.cT ≠ 0)
    (hw : (onRep U hv A).HighestColumn η w)
    (hb : IsAdjoint B) (ht : (onRep U hv B).HighestColumn θ t)
    (hl : ∀ a, (D.E a)ᴴ * w' = t a () • w) : n ≤ m := by
  let P := D.product t
  let R := onRep U hv A
  have hr (i : J) : P * R.E i = A'.lc (eVec U i) * P := by
    have hq := D.product_lc hb t (eVec U i)
    have he : B.lc (eVec U i) * t = 0 := ht.raised i
    rw [he] at hq
    exact (sub_eq_zero.mp (hq.trans (by simp [product]))).symm
  have ht0 : (tᴴ * t) () () ≠ 0 := by
    intro hz
    apply ht.nonzero
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    ext i k
    cases i
    cases k
    exact hz
  have he : Pᴴ * w' = (tᴴ * t) () () • w := by
    simp only [P,product,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,
      Matrix.smul_mul,hl,smul_smul]
    rw [Matrix.mul_apply,Finset.sum_smul]
    rfl
  have hz {Y : Matrix (Fin n) Unit ℂ} (hy : P * Y = 0) : wᴴ * Y = 0 := by
    have hq := congrArg (fun A => Aᴴ * Y) he
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_smul,
      Matrix.smul_mul,Matrix.mul_assoc,hy,Matrix.mul_zero] at hq
    exact (smul_eq_zero.mp hq.symm).resolve_left (star_ne_zero.mpr ht0)
  have ho (X : One n) (hx : R.Lowered w X) (Y : Matrix (Fin n) Unit ℂ)
      (hy : P * Y = 0) : Xᴴ * Y = 0 := by
    induction hx generalizing Y with
    | start c => rw [conjTranspose_mul,Matrix.mul_assoc,hz hy,Matrix.mul_zero]
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [conjTranspose_add,Matrix.add_mul,ih₁ _ hy,ih₂ _ hy,add_zero]
    | smul z _ ih => rw [conjTranspose_smul,Matrix.smul_mul,ih _ hy,smul_zero]
    | lower i _ ih =>
      rw [conjTranspose_mul,Matrix.mul_assoc,RootBrackets.F,conjTranspose_conjTranspose]
      apply ih
      rw [← Matrix.mul_assoc,hr,Matrix.mul_assoc,hy,Matrix.mul_zero]
  have hi : Function.Injective (mulLeftLinearMap Unit ℂ P) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro Y hY
    simpa using ho 1 (RootBasis.Lowered.all hw hA 1) Y hY
  simpa [Module.finrank_matrix] using LinearMap.finrank_le_finrank_of_injective hi

end Transition

theorem Chain.Generated.monotone {C : Chain U ρ θ ν τ h} {T : Tower V h}
    (_g : C.Generated T) : Monotone (fun j => (T.level j).n) :=
  T.monotone

end ShortRoot
end Kpz.ThermalCurrent
