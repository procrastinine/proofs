module

public import Quench.Matrices.GramBlock
public import Quench.Three.Fusion.Tensor

/-!
# Factoring every cut bond to obtain a complex block transfer
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Heat.Block

open Potts Matrix
open scoped Classical

universe u
variable {C X : Type u} [Fintype C] [Fintype X] [DecidableEq X]
  {n l : ℕ} {U : Matrix C X ℝ}


def unit (U : Matrix C X ℝ) (c : C) := vecMulVec (U c) (U c)

def column (U : Matrix C X ℝ) (a : C → ℝ) :=
  ∑ c, a c • unit U c

omit [Fintype X] [DecidableEq X] in
theorem column_gram {a : C → ℝ} (ha : ∀ c, 0 ≤ a c) : Gram (column U a) := by
  let V : Matrix X C ℝ := fun i c => U c i * Real.sqrt (a c)
  refine ⟨C,inferInstance,V,?_⟩
  ext i j
  rw [column,Matrix.sum_apply,Matrix.mul_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [transpose_apply]
  simp only [unit,vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,V]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (ha c), mul_comm]

def wire (U : Matrix C X ℝ) (x : Fin n → C) :=
  ringProduct fun i => unit U (x i)

def packet (U : Matrix C X ℝ) (a : (Fin n → C) → ℂ) :=
  ∑ x, a x • (wire U x).map Complex.ofReal

theorem packet_power (U : Matrix C X ℝ) (a : C → ℝ) (n : ℕ) :
    packet U (fun x : Fin n → C => ((∏ i, a (x i) : ℝ) : ℂ)) =
      (column U a ^ n).map Complex.ofReal := by
  rw [column, ← ringProduct_const n, ringProduct_sum (fun _ : Fin n => fun c => a c • unit U c)]
  ext i j
  simp only [packet,Matrix.map_apply,Matrix.sum_apply, Complex.ofReal_sum,
    Matrix.smul_apply, smul_eq_mul,wire]
  refine sum_congr rfl fun x _ => ?_
  rw [ringProduct_smul (fun i => a (x i)) (fun i => unit U (x i))]
  simp only [Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]

theorem packet_join (a : (Fin n → C) → ℂ) (b : (Fin l → C) → ℂ)
    {d : (Fin (n+l) → C) → ℂ} (hd : ∀ x y, d (Fin.append x y) = a x * b y) :
    packet U a * packet U b = packet U d := by
  unfold packet
  rw [← Equiv.sum_comp (Fin.appendEquiv n l),Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change _ = d (Fin.append x y) • (wire U (Fin.append x y)).map _
  have hw : wire U (Fin.append x y) = wire U x * wire U y := by
    rw [wire,ringProduct_add]
    simp only [Fin.append_left,Fin.append_right,wire]
  rw [hd,hw,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  exact (Matrix.map_mul (f := Complex.ofRealHom)).symm

omit [Fintype C] in
theorem wire_reverse (U : Matrix C X ℝ) (x : Fin n → C) :
    wire U (fun i => x i.rev) = (wire U x)ᵀ := by
  induction n with
  | zero => simp [wire,ringProduct]
  | succ n ih =>
    have he : wire U x =
        wire U (fun i : Fin n => x i.castSucc) * unit U (x (Fin.last n)) := by
      unfold wire
      rw [ringProduct,List.ofFn_succ',List.prod_concat]
      rfl
    rw [he, transpose_mul, ← ih, wire, ringProduct_succ, Fin.rev_zero]
    simp only [Fin.rev_succ,wire,unit,transpose_vecMulVec]

theorem packet_reflect (a : (Fin n → C) → ℂ) :
    (packet U a)ᴴ = packet U (fun x => star (a (fun i => x i.rev))) := by
  unfold packet
  rw [conjTranspose_sum,← Equiv.sum_comp ((Fin.revPerm (n := n)).arrowCongr (Equiv.refl C))]
  refine sum_congr rfl fun x _ => ?_
  simp only [conjTranspose_smul]
  change star (a (fun i => x i.rev)) • (Matrix.map (wire U fun i => x i.rev) Complex.ofReal)ᴴ = _
  rw [wire_reverse]
  ext i j
  simp

omit [Fintype C] in
theorem wire_trace (hn : 0 < n) (x : Fin n → C) :
    trace (wire U x) = ∏ i, (U * Uᵀ) (x i) (x (finRotate n i)) := by
  rw [wire,ringProduct_trace hn]
  simp only [Matrix.mul_apply,transpose_apply]
  rw [Fintype.prod_sum (fun i : Fin n => fun t : X => U (x i) t * U (x (finRotate n i)) t)]
  conv_rhs => rw [← Equiv.sum_comp ((finRotate n).symm.arrowCongr (Equiv.refl X))]
  refine sum_congr rfl fun f _ => ?_
  simp only [unit,vecMulVec_apply,Equiv.arrowCongr_apply,Equiv.symm_symm,Function.comp_apply,
    Equiv.refl_apply,prod_mul_distrib]
  rw [Equiv.prod_comp (finRotate n) (fun i => U (x i) (f i)), mul_comm]

theorem packet_trace (hn : 0 < n) (a : (Fin n → C) → ℂ) :
    trace (packet U a) = ∑ x, a x * ((∏ i, (U * Uᵀ) (x i) (x (finRotate n i)) : ℝ) : ℂ) := by
  rw [packet,trace_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [trace_smul, ← wire_trace hn]
  simp [trace,smul_eq_mul]

end Quench.Heat.Block
end
