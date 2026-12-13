module

public import Squeezing.WeakAxisPairsLineAverage

@[expose] public section

/-!
# Singlet energy on an ordered set of sites

The ordering can be any bijection from an interval to the sites of the
graph. The change in a two-site occupation probability is estimated
using the singlet component that retains the held reversal.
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


variable {r : ℕ}

def links (q : Fin (r+1) ≃ Fin N) :=
  ∑ e : Fin r, GraphSpin.singlet (q e.castSucc) (q e.succ)

theorem links_eval (q : Fin (r+1) ≃ Fin N) (v : Space N) :
    expval (links q) v =
      ∑ e : Fin r, ‖GraphSpin.singlet (q e.castSucc) (q e.succ) v‖^2 := by
  simp only [links,eval_sum,GraphSpin.singlet_form]

theorem links_nn (q : Fin (r+1) ≃ Fin N) (v : Space N) : 0 ≤ expval (links q) v := by
  rw [links_eval]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem occ_move (p : Equiv.Perm (Fin N)) (i : Fin N) (v : Space N) :
    permute p (occ i v) = occ (p i) (permute p v) := by
  simp only [occ,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,Radius.Cells.site_relabel]

theorem singlet_commute (i j : Fin N) : Commute (GraphSpin.singlet i j) (number N) := by
  rw [Radius.number_eq]
  exact (commute_scale (Commute.one_right _) _).sub_right (GraphSpin.singlet_rotational i j).x

theorem singlet_number (i j : Fin N) (v : Space N) :
    expval (number N) (GraphSpin.singlet i j v) =
      expval (number N * GraphSpin.singlet i j) v := by
  have hh := (GraphSpin.singlet_rotational i j).symmetric
  rw [expval,expval,hh.apply_clm,←mul_apply_eq_comp,(singlet_commute i j).eq]
  rw [←mul_apply_eq_comp,mul_assoc,GraphSpin.singlet_idem]

def joint (v : Space N) (i j : Fin N) := ‖occ j (occ i v)‖

theorem joint_symm (v : Space N) (i j : Fin N) : joint v i j = joint v j i := by
  rw [joint,joint,←mul_apply_eq_comp,(occ_commute j i).eq,mul_apply_eq_comp]

theorem joint_shift (v : Space N) (hi : i ≠ j) (hk : i ≠ k) :
    |joint v i j - joint v i k| ≤ 2*‖occ i (GraphSpin.singlet j k v)‖ := by
  let p := Equiv.swap j k
  have hp : joint v i j = ‖occ k (occ i (permute p v))‖ := by
    have hh := (permute p).norm_map (occ j (occ i v))
    rw [occ_move,occ_move,show p i = i from Equiv.swap_apply_of_ne_of_ne hi hk,
      show p j = k from Equiv.swap_apply_left j k] at hh
    exact hh.symm
  rw [abs_sub_comm,hp,joint]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [←map_sub,←map_sub]
  refine (Conditioned.occ_norm k _).trans_eq ?_
  rw [GraphSpin.singlet_apply,map_smul,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  unfold p
  ring

theorem joint_estimate (q : Fin (r+1) ≃ Fin N) (v : Space N) :
    Line.Estimate q (joint v)
      (fun i e => ‖occ i (GraphSpin.singlet (q e.castSucc) (q e.succ) v)‖) :=
  ⟨joint_symm v,fun _ _ hi hk => joint_shift v hi hk⟩


theorem joint_value (v : Space N) (i j : Fin N) :
    joint v i j^2 = expval (occ i * occ j) v := by
  have hh : occ i (occ j (occ i v)) = (occ i * occ j) v := by
    rw [←mul_apply_eq_comp,←mul_apply_eq_comp,mul_assoc,(occ_commute j i).eq,
      ←mul_assoc,occ_sq]
  rw [joint,←occ_eval,expval,←move (occ_star i),hh,expval]

theorem path_bound (hw : Regular W) (q : Fin (r+1) ≃ Fin N) {t : ℝ} (ht : 0 < t)
    (v : Space N) :
    expval (close W) v ≤
      (2/(N:ℝ)+2/t)*‖number N v‖^2 + 8*t*expval (number N * links q) v := by
  have hh := Line.integrate hw (joint_estimate q v) ht
  rw [sum_comm (f:=fun i (e : Fin r) => ‖occ i
    (GraphSpin.singlet (q e.castSucc) (q e.succ) v)‖^2)] at hh
  simp only [joint_value,←number_eval,singlet_number] at hh
  rw [←square_form (Radius.number_star _)]
  simp only [close,links,number,sum_mul,mul_sum,eval_sum,expval_rsmul] at hh ⊢
  rw [sum_comm (f:=fun i j => (2/(N:ℝ)+2/t)*expval (occ i * occ j) v)] at hh
  exact hh

theorem path_sector (hw : Regular W) (q : Fin (r+1) ≃ Fin N) {t : ℝ} (ht : 0 < t)
    (hv : number N v = (ℓ:ℂ) • v) :
    expval (close W) v ≤ (2/(N:ℝ)+2/t)*ℓ^2*‖v‖^2 + 8*t*ℓ*expval (links q) v := by
  refine (path_bound hw q ht v).trans_eq ?_
  rw [expval,mul_apply_eq_comp,move (Radius.number_star _),hv,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_left,
    Complex.conj_ofReal,Complex.re_ofReal_mul,expval]
  ring


theorem path (hw : Regular W) (q : Fin (r+1) ≃ Fin N) (v : Space N) :
    expval (close W) v ≤ 4*‖number N v‖^2/N + 8*N*expval (number N * links q) v := by
  have hn : 0 < (N:ℝ) := by
    have hi := (q 0).isLt
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hi
  refine (path_bound hw q hn v).trans_eq ?_
  ring

end Pairs
end Squeezing.WeakAxis
