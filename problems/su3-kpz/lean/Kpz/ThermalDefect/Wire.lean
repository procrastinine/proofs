import Kpz.ThermalDefect.ProbeMap

/-!
# Register maps and the physical probe

We allow rectangular register maps. Taking a derivative of the
intertwining identity then treats invariant subspaces and quotients
at the same time as changes of basis.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}


variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def Wire (J : Matrix ι κ ℂ) (X : PairM ι A) (Y : PairM κ A) : Prop :=
  X * (J ⊗ₖ (1 : Mat A)) = (J ⊗ₖ (1 : Mat A)) * Y

namespace Wire

variable {J : Matrix ι κ ℂ} {U U' : PairM ι A} {W W' : PairM κ A}

omit [DecidableEq ι] [DecidableEq κ] in
theorem entry_iff :
    Wire J U W ↔ ∀ a b i j, (∑ k, U (a,i) (k,j) * J k b) =
      ∑ k, J a k * W (k,i) (b,j) := by
  constructor
  · intro h a b i j
    unfold Wire at h
    have e := congrFun (congrFun h (a,i)) (b,j)
    simpa only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
      mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_eq',Finset.sum_ite_eq,
      Finset.mem_univ,ite_true] using e
  · intro h
    unfold Wire
    ext ⟨a,i⟩ ⟨b,j⟩
    simpa only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
      mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_eq',Finset.sum_ite_eq,
      Finset.mem_univ,ite_true] using h a b i j

omit [DecidableEq ι] [DecidableEq κ] in
lemma mul (h : Wire J U W) (k : Wire J U' W') : Wire J (U * U') (W * W') := by
  unfold Wire at *
  rw [Matrix.mul_assoc,k,← Matrix.mul_assoc,h,Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
lemma add (h : Wire J U W) (k : Wire J U' W') : Wire J (U + U') (W + W') := by
  unfold Wire at *
  rw [Matrix.add_mul, Matrix.mul_add, h, k]

omit [DecidableEq ι] [DecidableEq κ] in
lemma smul (h : Wire J U W) (z : ℂ) : Wire J (z • U) (z • W) := by
  unfold Wire at *
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

lemma inverse (h : Wire J U W) (hu : IsUnit U) (hw : IsUnit W) :
    Wire J (Ring.inverse U) (Ring.inverse W) := by
  unfold Wire at *
  have e := congrArg (fun T => Ring.inverse U * T * Ring.inverse W) h
  simpa only [← Matrix.mul_assoc, Ring.inverse_mul_cancel _ hu, Matrix.one_mul,
    Matrix.mul_assoc _ W (Ring.inverse W),Ring.mul_inverse_cancel _ hw, Matrix.mul_one] using e.symm

lemma lift (h : Wire J U W) (B : Type) [Fintype B] [DecidableEq B] :
    Wire (J ⊗ₖ (1 : Mat A)) (auxHom _ B U) (auxHom _ B W) := by
  unfold Wire at *
  rw [auxHom_apply, auxHom_apply, ← mul_kronecker_mul, ← mul_kronecker_mul, h]

omit [NeZero m] [NeZero d] in
lemma remote (J : Matrix ι κ ℂ) (P : PairM (Fin d) (Cfg d m)) :
    Wire (J ⊗ₖ (1 : One d)) (eB2 ι P) (eB2 κ P) := by
  apply entry_iff.mpr
  rintro ⟨a,i⟩ ⟨b,j⟩ x y
  simp only [Fintype.sum_prod_type, eB2_apply, kronecker_apply, Matrix.one_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp [mul_comm]

omit [NeZero d] in
lemma move (Q : RationalSquare V) (m : ℕ) [NeZero m] (h : ∀ z, Wire J (F z) (H z))
    (z : ℝ) : Wire (J ⊗ₖ (1 : One d)) (Probe.moved Q (0 : Fin m) m F z)
      (Probe.moved Q (0 : Fin m) m H z) := by
  rw [Probe.moved, Probe.moved, Ad, Ad, ← eB2_conjTranspose, ← eB2_conjTranspose]
  exact ((remote _ _).mul ((h z).lift _)).mul (remote _ _)

omit [NeZero m] in
lemma forget {U : PairM ι (Cfg d m)} {W : PairM κ (Cfg d m)}
    (h : Wire (J ⊗ₖ (1 : One d)) (eA2 (Fin d) U) (eA2 (Fin d) W)) :
    Wire J U W := by
  apply entry_iff.mpr
  intro a b x y
  have e := entry_iff.mp h (a,0) (b,0) x y
  simpa only [Fintype.sum_prod_type, eA2_apply, kronecker_apply, Matrix.one_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const_zero] using e

end Wire
end Kpz.ThermalDefect
