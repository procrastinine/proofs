module

public import Quench.Potts.Columns.BlockControl

/-!
# Detecting a spatial gap at arbitrary fixed real field
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Slab

open Matrix Heat
open scoped Classical

universe u
variable {C Y : Type u} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  {β d : ℝ} {n l p : ℕ} {a : C → ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)


open Real

private def V (U : Matrix (Ω p) Y ℝ) (β d : ℝ) (a : C → ℝ) :=
  Matrix.of fun x i => √(path β a d x) * U x i

omit [Fintype C] in
theorem path_pos (hβ : 0 < β) (hd : 0 < d) (a : C → ℝ) (x : Ω p) :
    0 < path β a d x := by
  refine prod_pos fun i _ => ?_
  exact mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (δ_nonneg _ _) (mul_pos hd hβ))

omit [DecidableEq Y] [Fintype Y] in
private theorem transfer_eq (hβ : 0 < β) (hd : 0 < d)
    (U : Matrix (Ω p) Y ℝ) (a : C → ℝ) :
    transfer U β a d = (V U β d a)ᵀ * V U β d a := by
  ext i j
  rw [transfer,Block.column,Matrix.sum_apply,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [transpose_apply]
  simp only [V,of_apply,Matrix.smul_apply,smul_eq_mul,Block.unit,vecMulVec_apply]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (path_pos hβ hd _ _).le]

omit [Fintype C] [DecidableEq C] in
private theorem trace_swap {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X Y ℝ) (n : ℕ) :
    trace ((Aᵀ * A)^(n+1)) = trace ((A * Aᵀ)^(n+1)) := by
  have h (k : ℕ) : (Aᵀ * A)^k * Aᵀ = Aᵀ * (A * Aᵀ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih,pow_succ' (A * Aᵀ),Matrix.mul_assoc,Matrix.mul_assoc]
  rw [pow_succ,← Matrix.mul_assoc,h,trace_mul_cycle,pow_succ']

variable [Nonempty C] {U : Matrix (Fin p → C) Y ℝ}

omit [DecidableEq Y] in
private theorem minor (hβ : 0 < β) (hp : 0 < p)
    (hU : U * Uᵀ = interface β (p:ℝ)⁻¹ p) (a : C → ℝ) :
    Nonempty (Minorization (V U β (p:ℝ)⁻¹ a * (V U β (p:ℝ)⁻¹ a)ᵀ) (exp (q C * β))) := by
  let d := (p:ℝ)⁻¹
  let w (x : Ω p) := √(path β a d x)
  have hd : 0 < d := by unfold d; positivity
  have hw (x : Ω p) : 0 < w x := sqrt_pos.mpr (path_pos hβ hd _ _)
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  have he (x y : Ω p) : (V U β d a * (V U β d a)ᵀ) x y =
      w x * w y * interface β d p x y := by
    rw [← hU,Matrix.mul_apply,Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [transpose_apply,transpose_apply]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨⟨w,fun x => (hw x).le,?_,Real.one_le_exp_iff.mpr (mul_nonneg hq hβ.le),?_,?_⟩⟩
  · intro h
    exact (hw (fun _ => Classical.arbitrary C)).ne' (congrFun h _)
  · intro x y
    rw [he]
    refine le_mul_of_one_le_right (mul_nonneg (hw _).le (hw _).le) ?_
    rw [interface,of_apply]
    exact one_le_prod₀ (fun i _ => le_add_of_nonneg_right
      (mul_nonneg (by positivity) (δ_nonneg _ _)))
  · intro x y
    rw [he,mul_comm (exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw _).le (hw _).le)
    have hsum : q C*β = ∑ _i : Fin p, q C*(d*β) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold d
      field_simp
    rw [interface,of_apply,hsum,Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => add_nonneg zero_le_one
      (mul_nonneg (by positivity) (δ_nonneg _ _))) (fun i _ => ?_)
    refine (add_le_add_right (mul_le_of_le_one_right (by positivity)
      (δ_le_one _ _)) _).trans ?_
    rw [add_comm]
    exact Real.add_one_le_exp _

theorem partitions (hβ : 0 < β) (a : C → ℝ) (n : ℕ) :
    Z β a (n+1)^2 ≤ (1+(1-(exp (q C * β))⁻¹)^n * (exp (q C * β)-1))^2 *
      Z β a (2*(n+1)) := by
  refine le_of_tendsto_of_tendsto ((bare_limit β a _).pow 2)
    ((bare_limit β a _).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  obtain ⟨Y,hY,U,hU⟩ := interface_gram (C := C) p hβ (by positivity : 0 < (p:ℝ)⁻¹)
  obtain ⟨D⟩ := minor hβ hp hU.symm a
  obtain ⟨P⟩ := D.peak ⟨Y,hY,V U β (p:ℝ)⁻¹ a,rfl⟩
  rw [bare_eq hU.symm (by omega) hp,bare_eq hU.symm (by omega) hp,
    transfer_eq hβ (by positivity),trace_swap]
  have ht : trace (((V U β (p:ℝ)⁻¹ a)ᵀ * V U β (p:ℝ)⁻¹ a) ^ (2*(n+1))) =
      trace ((V U β (p:ℝ)⁻¹ a * (V U β (p:ℝ)⁻¹ a)ᵀ) ^ (2*(n+1))) := by
    rw [show 2*(n+1) = (2*n+1)+1 by omega,trace_swap]
  rw [ht]
  exact P.partitions (D.tail P n)

variable (C) in
theorem test (hβ : 0 < β) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : C → ℝ, RealTest β a n r := by
  let W := Real.exp (q C * β)
  have hw : 1 ≤ W := Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) hβ.le)
  have hx : 0 ≤ 1-W⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hw)
  have hy : 1-W⁻¹ < 1 := sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans_le hw))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hx hy
  have hq : Tendsto (fun n : ℕ => (1 + (1-W⁻¹)^n * (W-1))^2) atTop (𝓝 1) := by
    simpa using ((ht.mul_const (W-1)).const_add 1).pow 2
  obtain ⟨k,hk⟩ := (hq.eventually_lt_const (lt_add_of_pos_right 1 hr)).exists
  exact ⟨k+1,Nat.succ_pos _,fun a => (partitions hβ a k).trans_lt
    (mul_lt_mul_of_pos_right hk (Z_pos _ _ _))⟩

end Quench.Potts.Spatial.Slab
end
