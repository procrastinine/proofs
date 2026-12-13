module

public import Quench.Potts.Columns.FieldMesh

/-!
# A marked column and its positive insertion

After rotating the mesh, all slices of the source belong to one
column. Cyclicity removes the choice of the source site.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial.Field

open Heat Matrix
open scoped Classical
variable {C : Type*} [Fintype C] [DecidableEq C] {n m L j : ℕ}
    {β t s : ℝ}
local notation "X" => (Fin n → C)

variable [Nonempty C]

def transfer (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (β : ℝ) (m : ℕ) :=
  scalar C β • column (C := C) (fun _ : Fin m => 1/(m:ℝ)*β)

theorem gram (hβ : 0 ≤ β) (m : ℕ) : Gram (transfer C β m) := by
  have hd (i : Fin m) : 0 ≤ 1/(m:ℝ)*β := by positivity
  obtain ⟨V,hV,U,hU⟩ := column_gram (C := C) hd
  refine ⟨V,hV,Real.sqrt (scalar C β) • U,?_⟩
  rw [transfer,hU,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt (show 0 ≤ scalar C β from (Real.exp_pos _).le)]

theorem transfer_nonneg (hβ : 0 ≤ β) (a b : Fin m → C) : 0 ≤ transfer C β m a b := by
  rw [transfer,Matrix.smul_apply,smul_eq_mul]
  refine mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (prod_nonneg fun k _ => ?_))
  exact add_nonneg zero_le_one (mul_nonneg (by have : 0 ≤ q C := Nat.cast_nonneg _;positivity)
    (δ_nonneg _ _))

omit [Nonempty C] in
theorem paths [NeZero m] (β s : ℝ) (i : Fin n) (f : C → ℝ) :
    trace (row β s i f (1 / m) ^ m) =
    ∑ x : Fin m → Fin n → C, pathWeight (rectangle (finRotate n) (1/(m:ℝ)*β)) x *
      Real.exp (s * intervalMean m (fun t => f (x t i))) := by
  rw [trace_power_paths (NeZero.pos _)]
  refine sum_congr rfl fun x _ => ?_
  simp only [row,diagonal_mul,prod_mul_distrib,pathWeight,intervalMean,
    ← Real.exp_sum, ← mul_sum]
  rw [mul_comm]
  congr 2
  ring

theorem rotated (hβ : 0 ≤ β) (x : Fin m → Fin n → C) :
    scalar C β ^ n * pathWeight (rectangle (finRotate n) (1/(m:ℝ)*β)) x =
      pathWeight (transfer C β m) (Twist.transposeArray (Fin m) (Fin n) C x) := by
  have hd (i : Fin m) : 0 ≤ 1/(m:ℝ)*β := by positivity
  simp only [pathWeight,transfer,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,column_cycle hd]
  congr 1
  dsimp only [rectangle, columnWeight, Twist.transposeArray]
  rw [Finset.prod_comm]
  simp only [prod_mul_distrib]
  rfl

def columnMean (f : C → ℝ) (x : Fin m → C) := intervalMean m (fun t => f (x t))

theorem laplace [NeZero m] (hβ : 0 ≤ β) (s : ℝ) (i : Fin n) (f : C → ℝ) :
    approx β s i f m =
    ∑ x : Fin n → Fin m → C, pathWeight (transfer C β m) x *
      Real.exp (s * columnMean f (x i)) := by
  rw [approx,paths,mul_sum]
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  rw [← mul_assoc,rotated hβ]
  rfl

def insertion (s : ℝ) (f : C → ℝ) (m : ℕ) :=
  diagonal fun x : Fin m → C => Real.exp (s * columnMean f x)

theorem approx_eq [NeZero m] (hβ : 0 ≤ β) (s : ℝ) (i : Fin n) (f : C → ℝ) :
    approx β s i f m = trace (insertion s f m * transfer C β m ^ n) := by
  let : NeZero n := ⟨(Nat.zero_le _ |>.trans_lt i.isLt).ne'⟩
  have h := spinWord_move (transfer C β m) (fun x => Real.exp (s * columnMean f x))
    (fun _ => 1) i i
  rw [laplace hβ]
  simpa only [insertion,spinWord,sub_self,Fin.val_zero,pow_zero,Nat.sub_zero,
    diagonal_one,Matrix.mul_one,mul_one] using h.symm

end Quench.Potts.Spatial.Field
end
