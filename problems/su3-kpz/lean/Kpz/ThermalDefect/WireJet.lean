import Kpz.ThermalDefect.Wire

/-!
# The entrance insertion respects invariant subspaces

All maps in the exact sequence act on registers. They may therefore
be taken through the coefficient extraction and the encoding of a cell.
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

def mulFrom (J : Matrix A B ℂ) : Mat B →ₗ[ℂ] Matrix A B ℂ where
  toFun W := J * W
  map_add' _ _ := Matrix.mul_add ..
  map_smul' _ _ := Matrix.mul_smul ..

def mulOnto (J : Matrix A B ℂ) : Mat A →ₗ[ℂ] Matrix A B ℂ where
  toFun U := U * J
  map_add' _ _ := Matrix.add_mul ..
  map_smul' _ _ := Matrix.smul_mul ..

omit [DecidableEq A] [DecidableEq B] in
theorem jet_register {J : Matrix A B ℂ} {U : ℝ → Mat A} {W : ℝ → Mat B}
    (hu : Smooth U) (hw : Smooth W) (h : ∀ t, U t * J = J * W t) (n : ℕ) (z : ℝ) :
    iteratedDeriv n U z * J = J * iteratedDeriv n W z := by
  let L := ((mulOnto J).restrictScalars ℝ).toContinuousLinearMap
  let R := ((mulFrom J).restrictScalars ℝ).toContinuousLinearMap
  change L _ = R _
  refine (jet_map L hu n z).symm.trans (Eq.trans ?_ (jet_map R hw n z))
  have e : (fun u => L (U u)) = fun u => R (W u) := funext h
  exact congrArg (fun f : ℝ → Matrix A B ℂ => iteratedDeriv n f z) e

variable {J : Matrix ι κ ℂ}

lemma Wire.coefficient_map (h : ∀ z, Wire J (F z) (H z)) (Q : RationalSquare V)
    (hf : Smooth F) (hh : Smooth H) (hn : n < m) :
    Wire J (coefficient Q m F n) (coefficient Q m H n) := by
  apply Wire.forget (d:=d)
  rw [← moved_eq Q hf hn, ← moved_eq Q hh hn]
  exact jet_register (Probe.smooth_moved Q hf _ _) (Probe.smooth_moved Q hh _ _)
    (Wire.move Q m h) n 0

omit [NeZero d] [NeZero m] in
set_option maxHeartbeats 570000 in
theorem encode_entry (X : PairM ι (Cfg d m)) (a b : ι) (x y : Fin (d^m)) :
    encodeRegister ι d m X (a,x) (b,y) =
      X (a,finFunctionFinEquiv.symm x) (b,finFunctionFinEquiv.symm y) := by
  rw [kron_decomp X]
  simp only [encodeRegister, map_sum, map_smul, map_mul, Cells.extend_aux, Cells.extend_site]
  simp only [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.sum_apply, Matrix.smul_apply, kronecker_apply]
  rfl

omit [NeZero d] [NeZero m] in
lemma Wire.encode {U : PairM ι (Cfg d m)} {W : PairM κ (Cfg d m)} (h : Wire J U W) :
    Wire J (encodeRegister ι d m U) (encodeRegister κ d m W) := by
  apply entry_iff.mpr
  intro a b x y
  simp only [encode_entry]
  exact entry_iff.mp h ..

theorem Wire.response_map (h : ∀ z, Wire J (F z) (H z)) (Q : RationalSquare V)
    (hf : Smooth F) (hh : Smooth H) (hc : width c ≤ m) :
    Wire J (response Q m F c) (response Q m H c) := by
  unfold response
  apply Wire.encode
  unfold Wire
  let M := J ⊗ₖ (1 : Obs d m)
  change mulOnto M _ = mulFrom M _
  rw [map_sum, map_sum]
  simp only [mulOnto, mulFrom, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
  have he := Wire.coefficient_map h Q hf hh (m:=m) (n:=n)
    (by have := width_le.mp hc n hn; omega)
  unfold Wire at he
  rw [he]

end Kpz.ThermalDefect
