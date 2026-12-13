module

public import Squeezing.WeakAxisPairsPath
public import Squeezing.GraphDynamicsDeficit

@[expose] public section

/-!
# Total spin loss along a path

A distant swap can be written using adjacent swaps twice along a
subpath. Summing the resulting form bound controls the loss of total
spin for arbitrary states.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


open Radius (separation separation_self separation_symm separation_nn separation_path)
variable {r : ℕ}

theorem separate_step (v : Space N) (i j k : Fin N) :
    |separation v i k - separation v j k| ≤ 2*separation v i j := by
  have hr := separation_path v j i k
  rw [separation_symm v j i] at hr
  exact abs_le.mpr ⟨by linarith only [hr],by linarith only [separation_path v i j k]⟩

theorem diameter (q : Fin (r+1) ≃ Fin N) (v : Space N) (i j : Fin N) :
    separation v i j ≤ 2*∑ e : Fin r, separation v (q e.castSucc) (q e.succ) := by
  let f (x : Fin (r+1)) := separation v (q x) j
  have he (e : Fin r) :
      Line.upto f (q.symm i) e - Line.upto f (q.symm j) e ≤
        2*separation v (q e.castSucc) (q e.succ) := by
    have hh := separate_step v (q e.castSucc) (q e.succ) j
    have hd := separation_nn v (q e.castSucc) (q e.succ)
    unfold Line.upto f
    have hu := abs_le.mp hh
    split_ifs <;> linarith only [hu.1,hu.2,hd]
  have hh := sum_le_sum (s:=univ) fun e _ => he e
  rw [sum_sub_distrib,Line.telescope,Line.telescope,←mul_sum] at hh
  simp only [f,Equiv.apply_symm_apply,separation_self] at hh
  linarith only [hh]

theorem diameter_sq (q : Fin (r+1) ≃ Fin N) (v : Space N) (i j : Fin N) :
    separation v i j^2 ≤ 4*N*expval (links q) v := by
  have hr : r+1 = N := by simpa using Fintype.card_congr q
  have hr' : (r:ℝ) ≤ N := by exact_mod_cast (show r ≤ N by omega)
  let f (e : Fin r) := separation v (q e.castSucc) (q e.succ)
  have h : (∑ e, f e)^2 ≤ (r:ℝ)*expval (links q) v := by
    rw [links_eval]
    simpa [f,separation] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin r => (1:ℝ)) f
  refine (pow_le_pow_left₀ (separation_nn _ _ _) (diameter q v i j) 2).trans ?_
  rw [mul_pow]
  unfold f at h
  linarith only [h,mul_le_mul_of_nonneg_right hr' (links_nn q v)]

theorem deficit_path (q : Fin (r+1) ≃ Fin N) (v : Space N) :
    expval (deficit N) v ≤ 4*(N:ℝ)^2*expval (links q) v := by
  have hn : 0 < N := (q 0).pos
  have hn' : (N:ℝ) ≠ 0 := by positivity
  rw [←Radius.uniform_cost hn,Radius.singletCost]
  simp only [uniform_apply]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (diameter_sq q v i j) (by positivity)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem loss_path (q : Fin (r+1) ≃ Fin N) (v : Space N) :
    expval (GraphDynamics.loss N) v ≤ 8*(N:ℝ)^2*expval (links q) v := by
  linarith only [GraphDynamics.deficit_half (q 0).pos v,deficit_path q v]

end Pairs
end Squeezing.WeakAxis
