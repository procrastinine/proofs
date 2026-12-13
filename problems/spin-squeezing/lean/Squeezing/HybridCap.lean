module

public import Squeezing.HybridCasimir

@[expose] public section


/-! The full qubit Hilbert-space Casimir bound from the two-site Pauli identity. -/
noncomputable section
namespace Squeezing.HybridCap
open ChainOperators SpinTraces CollectiveTraces OAT Exchange GuardHilbert HybridCasimir
open scoped BigOperators InnerProductSpace
variable {N : ℕ}

def dotOp (i j : Fin N) : Op N :=
  localOp X i * localOp X j + localOp Y i * localOp Y j + localOp Z i * localOp Z j

theorem pauli_pair (i j : Fin N) (h : i ≠ j) (v : Space N) :
    dotOp i j v = (2:ℂ) • permute (Equiv.swap i j) v - v := by
  apply PiLp.ext; intro x
  have hId : Function.update (Function.update x i (x i)) j (x j) = x := by
    simp [Function.update_eq_self]
  have hSwap : Function.update (Function.update x i (x j)) j (x i) =
      fun k => x ((Equiv.swap i j) k) := by
    funext k
    by_cases hi : k=i
    · subst k; simp [h]
    by_cases hj : k=j
    · subst k; simp
    simp [Function.update_of_ne hi,Function.update_of_ne hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  change localOp X i (localOp X j v) x + localOp Y i (localOp Y j v) x +
    localOp Z i (localOp Z j v) x = 2 * v (fun k => x ((Equiv.swap i j) k)) - v x
  rw [←hSwap]
  simp only [localOp_apply,Function.update_of_ne h.symm,Fintype.sum_bool]
  cases hi : x i <;> cases hj : x j <;> rw [hi,hj] at hId <;>
    simp [X,Y,Z,sign] <;> rw [hId] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem pauli_same (i : Fin N) (v : Space N) :
    dotOp i i v = (3:ℂ) • v := by
  apply PiLp.ext; intro x
  change localOp X i (localOp X i v) x + localOp Y i (localOp Y i v) x +
    localOp Z i (localOp Z i v) x = 3 * v x
  rw [same_site,same_site,same_site]
  have hh := Function.update_eq_self i x
  simp only [localOp_apply,Fintype.sum_bool]
  cases h : x i <;> rw [h] at hh <;> simp [X,Y,Z,sign] <;> ring_nf <;> norm_num [Complex.I_sq] <;> rw [hh]

private theorem pair_upper (i j : Fin N) (v : Space N) (hv : ‖v‖ = 1) :
    expval (dotOp i j) v ≤ 1 + (if i = j then 2 else 0) := by
  by_cases h : i=j
  · subst j
    norm_num [expval,pauli_same,inner_smul_right,hv]
  · have he : (⟪v,permute (Equiv.swap i j) v⟫_ℂ).re ≤ 1 := calc
      _ ≤ ‖⟪v,permute (Equiv.swap i j) v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖v‖*‖permute (Equiv.swap i j) v‖ := norm_inner_le_norm _ _
      _ = 1 := by simp [hv]
    simp [expval,pauli_pair i j h,inner_sub_right,inner_smul_right,h,hv]
    linarith

theorem casimir_sum (N : ℕ) : casimir N =
    ((1/4 : ℝ):ℂ) • ∑ i, ∑ j, dotOp (N:=N) i j := by
  rw [casimir,x_halfSpin,y_halfSpin,z_halfSpin]
  have sqH (A : Single) : (halfSpin N A)^2 = ((1/4:ℝ):ℂ) • (sumLocal N A * sumLocal N A) := by
    apply ContinuousLinearMap.ext; intro v
    change (1/2:ℂ) • sumLocal N A ((1/2:ℂ) • sumLocal N A v) =
      ((1/4:ℝ):ℂ) • sumLocal N A (sumLocal N A v)
    rw [map_smul,smul_smul]
    norm_num
  rw [sqH,sqH,sqH]
  have hh : (∑ i, ∑ j, dotOp (N:=N) i j) =
      sumLocal N X * sumLocal N X + sumLocal N Y * sumLocal N Y + sumLocal N Z * sumLocal N Z := by
    unfold sumLocal dotOp
    simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun i j : Fin N => localOp X i * localOp X j),
        Finset.sum_comm (f:=fun i j : Fin N => localOp Y i * localOp Y j),
        Finset.sum_comm (f:=fun i j : Fin N => localOp Z i * localOp Z j)]
  rw [hh,smul_add,smul_add]

/-- The sharp spin-Casimir cap holds on every normalized many-body state. -/
theorem casimir_upper (v : Space N) (hv : ‖v‖=1) :
    expval (casimir N) v ≤ (N:ℝ)*(N+2)/4 := by
  rw [casimir_sum,expval_rsmul]
  have hs : (∑ i : Fin N, ∑ j : Fin N, expval (dotOp i j) v) ≤
       ∑ i : Fin N, ∑ j : Fin N, (1 + (if i=j then (2:ℝ) else 0)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair_upper i j v hv
  simp [Finset.sum_add_distrib] at hs
  simp only [expval, sum_apply,inner_sum,Complex.re_sum] at *
  linarith

/-- Sharp universal planar spectral cap, in the computational qubit space. -/
theorem planar_upper (v : Space N) (hv : ‖v‖=1) :
    expval ((jx N)^2+(transverse N 1 0)^2) v ≤ (N:ℝ)*(N+2)/4 := by
  have ht := casimir_upper v hv
  have hz : 0 ≤ (⟪v,((jz N)^2) v⟫_ℂ).re := by
    change 0 ≤ (⟪v,jz N (jz N v)⟫_ℂ).re
    rw [←PathQuench.transverse_z,←transverse_symmetric 0 1]
    exact inner_self_nonneg (𝕜:=ℂ) (x:=transverse N 0 1 v)
  simp only [casimir,expval,add_apply,inner_add_right,Complex.add_re] at *
  linarith
end Squeezing.HybridCap
