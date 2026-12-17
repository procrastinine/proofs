import Kpz.YangianBoundary.TwistRow

/-!
# The boundary Yangian identity

The outgoing order of an ordinary interval gives exactly one half
of the ordered spin used in the cut formula. Its incoming order
is independent of the spectral parameter, which is enough for the
differentiation identity.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {p i j : Fin L}
    (Q : RationalSquare V) (t : ℝ) (b : Fin N)

variable [NeZero L]

lemma sorted_nodes (n : ℕ) (hn : n ≤ L) :
    (nodes (Plan.segment L ordinaryPlan 0 n)).Pairwise (· < ·) := by
  induction n with
  | zero => simp [nodes,Plan.segment]
  | succ n ih =>
    rw [← Plan.segment_split L ordinaryPlan (Nat.zero_le n) (Nat.le_succ _),
      nodes_append,List.pairwise_append]
    refine ⟨ih (by omega),?_,?_⟩
    · rw [Plan.segment_one]
      cases Plan.slot L ordinaryPlan n <;> simp [nodes]
    · intro i hi j hj
      exact Nat.lt_of_lt_of_le (Plan.node hi).2 (Plan.node hj).1

lemma plain_sorted (L : ℕ) [NeZero L] :
    ((0:Fin L) :: nodes (plain L)).Pairwise (· < ·) := by
  rw [List.pairwise_cons]
  refine ⟨?_,sorted_nodes L le_rfl⟩
  intro i hi
  have hp := not_probe (plain L)
  have he : i ≠ 0 := fun e => hp (e ▸ hi)
  have hz : (0:Fin L).val = 0 := by simp
  omega

lemma plain_full (L : ℕ) [NeZero L] :
    ((0:Fin L) :: nodes (plain L)).toFinset = univ := by
  ext i
  simp only [List.mem_toFinset,List.mem_cons,mem_univ,iff_true]
  by_cases h : i = 0
  · exact Or.inl h
  right
  have hz : (0:Fin L).val = 0 := by simp
  have hi : 0 < i.val := by omega
  let a : Letter (0:Fin L) := ⟨i,Ne.symm h,0⟩
  refine List.mem_map.mpr ⟨a,?_,rfl⟩
  refine List.mem_filterMap.mpr ⟨i.val,?_,?_⟩
  · rw [List.mem_range'_1]
    omega
  · rw [Plan.slot,dite_eq_left ⟨hi,i.isLt⟩]
    rfl

lemma triangle_plain (L : ℕ) [NeZero L] :
    triangle V b (0::nodes (plain L)) = (1/2:ℂ) • ordered V (V.T b) L := by
  rw [triangle_sum b (plain_sorted L),plain_full,ordered_eq_sites,smul_smul]
  have h (j : Fin L) : univ.filter (· < j) = Iio j := by ext; simp
  simp only [h,Finset.smul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
  rw [wedge_sites b (mem_Iio.mp hi).ne]
  congr 1
  ring

def incoming (V : Rep G (Fin d)) (L : ℕ) [NeZero L] (b : Fin N) :=
  links V b (0:Fin L) (nodes (plain L)) - triangle V b (nodes (plain L))

lemma exchange_basis (L : ℕ) [NeZero L] :
    row Q (plain L) t * (t • loc 0 (V.T b) + incoming V L b) =
      (t • loc 0 (V.T b) - (1/2:ℂ) • ordered V (V.T b) L) * row Q (plain L) t := by
  have hz (a) (ha : a ∈ plain L) : a.shift = 0 :=
    Option.some.inj (Plan.member (S:=ordinaryPlan) (a:=0) (b:=L) ha).2.2.symm
  rw [incoming,← triangle_plain,triangle,← add_sub_assoc,← sub_sub,← Complex.coe_smul]
  exact row_exchange Q t b (plain_sites L) hz

lemma ordered_direction (V : Rep G (Fin d)) (v : Fin N → ℝ) (L : ℕ) :
    ordered V (V.act v) L = ∑ b, (v b:ℂ) • ordered V (V.T b) L := by
  simp only [ordered_eq_sites,Rep.act,loc_sum,loc_smul,map_sum,map_smul]
  conv_rhs =>
    enter [2,b]
    rw [smul_comm]
  rw [← Finset.smul_sum]
  congr 1
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (f:=fun b j => ∑ i ∈ Iio j, (v b:ℂ) •
    adM (sites V i j) (loc i (V.T b)))]
  exact sum_congr rfl fun j _ => Finset.sum_comm

theorem exchange_identity (L : ℕ) [NeZero L] (v : Fin N → ℝ) :
    ∃ Z : ChainOp d L, ∀ t : ℝ, row Q (plain L) t * (t • loc 0 (V.act v) + Z) =
      (t • loc 0 (V.act v) - (1/2:ℂ) • ordered V (V.act v) L) * row Q (plain L) t := by
  refine ⟨∑ b, (v b:ℂ) • incoming V L b,?_⟩
  intro t
  have he := congrArg (fun f : Fin N → ChainOp d L => ∑ b, (v b:ℂ) • f b)
    (funext (fun b => exchange_basis Q t b L))
  rw [ordered_direction]
  simp only [Rep.act,loc_sum,loc_smul,← Complex.coe_smul,Finset.smul_sum,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Matrix.mul_add,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,
    smul_comm (v _:ℂ) (t:ℂ),smul_comm (v _:ℂ) (1/2:ℂ)] at he ⊢
  exact he

end Kpz.Yangian.BoundaryRow
