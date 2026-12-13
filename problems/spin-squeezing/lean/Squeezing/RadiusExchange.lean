module

public import Squeezing.RadiusTorus
public import Squeezing.RadiusWindows
public import Squeezing.GraphSpinSinglet

@[expose] public section

/-!
# Singlet cost of a path and the total-spin deficit
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open GraphSpin (singlet singlet_apply singlet_form)

/-- Root of the singlet probability, with no normalization of the vector. -/
def separation (v : Space N) (i j : Fin N) := ‖singlet i j v‖

def singletCost (W : Mat N) (v : Space N) :=
  ∑ i, ∑ j, W i j * separation v i j ^ 2

theorem separation_nn (v : Space N) (i j : Fin N) : 0 ≤ separation v i j := norm_nonneg _

theorem separation_self (v : Space N) (i : Fin N) : separation v i i = 0 := by
  rw [separation,singlet_apply,Equiv.swap_self]
  change ‖(1/2:ℂ) • (v-v)‖ = _
  simp

theorem separation_symm (v : Space N) (i j : Fin N) : separation v i j = separation v j i := by
  rw [separation,separation,singlet_apply,singlet_apply,Equiv.swap_comm i j]

theorem separation_norm (v : Space N) (i j : Fin N) :
    separation v i j = 1/2 * ‖v-permute (Equiv.swap i j) v‖ := by
  rw [separation,singlet_apply,norm_smul,norm_div,norm_one,Complex.norm_ofNat]

theorem swap_norm_mul (v : Space N) (p q : Equiv.Perm (Fin N)) :
    ‖v - permute (p*q) v‖ ≤ ‖v-permute p v‖ + ‖v-permute q v‖ := by
  rw [permute_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (permute p v) _).trans_eq ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]

theorem separation_path (v : Space N) (i j k : Fin N) :
    separation v i k ≤ 2*separation v i j + separation v j k := by
  by_cases hik : k = i
  · rw [hik,separation_self]
    exact add_nonneg (mul_nonneg (by norm_num) (separation_nn _ _ _)) (separation_nn _ _ _)
  by_cases hjk : k = j
  · rw [hjk,separation_self]
    linarith only [separation_nn v i j]
  have he := Equiv.symm_trans_swap_trans j k (Equiv.swap i j)
  rw [Equiv.symm_swap,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hik hjk] at he
  have hs : Equiv.swap i j * (Equiv.swap j k * Equiv.swap i j) = Equiv.swap i k := he
  rw [separation_norm,separation_norm,separation_norm,←hs]
  linarith only [swap_norm_mul v (Equiv.swap i j) (Equiv.swap j k * Equiv.swap i j),
    swap_norm_mul v (Equiv.swap j k) (Equiv.swap i j)]

theorem separation_dot (v : Space N) (i j : Fin N) :
    separation v i j ^ 2 =
      (1/4 + (if i = j then 1/2 else 0))*‖v‖^2 -
        (expval (site X i * site X j) v + expval (site Y i * site Y j) v +
         expval (site Z i * site Z j) v) := by
  have he : site X i * site X j + site Y i * site Y j + site Z i * site Z j =
      ((1/4:ℝ):ℂ) • HybridCap.dotOp i j := by
    simp only [site,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,HybridCap.dotOp]
    push_cast
    module
  rw [←form_add,←form_add,he,expval_rsmul]
  by_cases hij : i=j
  · subst j
    rw [separation_self,expval,HybridCap.pauli_same,inner_smul_right]
    simp [←Complex.ofReal_pow]
    ring
  rw [separation,←singlet_form,expval,singlet_apply,inner_smul_right,inner_sub_right,
    expval,HybridCap.pauli_pair i j hij,inner_sub_right,inner_smul_right]
  simp [hij,←Complex.ofReal_pow]
  ring

theorem cost_identity (hr : ∀ i, ∑ j, W i j = 1) (v : Space N) :
    singletCost W v = (N/4 + W.trace/2) * ‖v‖^2 - expval (V W W W) v := by
  have h (i : Fin N) :
      ∑ j, W i j * ((1/4 + if i=j then 1/2 else 0) * ‖v‖^2) =
      (1/4 + W i i / 2) * ‖v‖^2 := by
    simp only [← mul_assoc,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,← Finset.sum_mul,
      hr,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  rw [singletCost,evaluate,component,component,component]
  simp only [separation_dot,mul_sub,Finset.sum_sub_distrib,h,eval_sum,expval_rsmul]
  rw [←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,←Finset.sum_div,Matrix.trace]
  simp only [Matrix.diag_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem uniform_cost (hn : 0 < N) (v : Space N) :
    singletCost (uniform N) v = expval (deficit N) v := by
  have hn' : 0 < (N:ℝ) := by positivity
  have hr (i : Fin N) : ∑ j, uniform N i j = 1 := by
    simp [uniform_apply,mul_inv_cancel₀ hn'.ne']
  rw [cost_identity hr,uniform_trace hn,V_uniform,deficit,eval_sub,expval_rsmul,
    expval_rsmul,eval_one]
  field_simp
  ring

theorem overlap_trace (ha : Averages A d) : (profile A 1).trace ≤ N*d := by
  rw [Matrix.trace]
  refine (Finset.sum_le_sum (g:=fun _ => d) fun i _ => ?_).trans_eq (by simp)
  rw [Matrix.diag_apply,overlap_entry]
  simpa only [sq] using ha.col_sq i

end Squeezing.Radius
