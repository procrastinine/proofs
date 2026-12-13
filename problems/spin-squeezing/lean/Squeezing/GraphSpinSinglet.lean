module

public import Squeezing.GraphSpinOrder

@[expose] public section

/-!
# Singlets and the number of reversed spins

A singlet projector kills a computational-basis configuration
whose two selected spins agree. Its expectation is therefore at
most the expected number of down spins on its two sites. Summing
this estimate gives a bound for any weighted array of edges.
-/

noncomputable section
namespace Squeezing.GraphSpin
open ChainOperators HybridQuench HybridGibbs GuardHilbert Exchange
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge]

def singlet (i j : Fin N) : Op N := (1/2:ℂ) • (1 - permutation (Equiv.swap i j))

def network (l r : Edge → Fin N) (J : Edge → ℝ) : Op N :=
  ∑ e, (J e:ℂ) • singlet (l e) (r e)

def degree (l r : Edge → Fin N) (J : Edge → ℝ) (i : Fin N) :=
  ∑ e, ((if l e=i then J e else 0)+(if r e=i then J e else 0))

def down (i : Fin N) (x : Config N) := if x i then (0:ℝ) else 1

theorem network_eq (l r : Edge → Fin N) (J : Edge → ℝ) :
    network l r J = HybridQuench.exchange l r (fun e => J e/2) := by
  unfold network HybridQuench.exchange singlet
  apply Finset.sum_congr rfl
  intro e _
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply,smul_apply,smul_apply,smul_smul]
  push_cast
  module

theorem network_rotational (l r : Edge → Fin N) (J : Edge → ℝ) :
    Rotational (network l r J) := by
  rw [network_eq]
  exact Rotational.exchange _ _ _

theorem network_form (l r : Edge → Fin N) (J : Edge → ℝ) (v : Space N) :
    expval (network l r J) v = ∑ e, J e * expval (singlet (l e) (r e)) v := by
  simp only [network,expval,sum_apply,smul_apply,inner_sum,Complex.re_sum,inner_smul_right,
    Complex.re_ofReal_mul]

theorem as_network (i j : Fin N) :
    singlet i j = network (fun _ : Unit => i) (fun _ => j) (fun _ => 1) := by
  simp [network]

theorem singlet_rotational (i j : Fin N) : Rotational (singlet i j) := by
  rw [as_network]
  exact network_rotational _ _ _

theorem singlet_apply (i j : Fin N) (v : Space N) :
    singlet i j v = (1/2:ℂ) • (v - permute (Equiv.swap i j) v) := rfl

theorem singlet_idem (i j : Fin N) : singlet i j * singlet i j = singlet i j := by
  have he (v : Space N) : permute (Equiv.swap i j) (permute (Equiv.swap i j) v) = v := by
    apply PiLp.ext
    intro x
    change v (fun k => x (Equiv.swap i j (Equiv.swap i j k))) = _
    exact congrArg (fun y : Config N => v y) (funext fun k =>
      congrArg x (Equiv.swap_apply_self _ _ _))
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp,singlet_apply,singlet_apply i j v,map_smul,map_sub,he]
  module

theorem singlet_form (i j : Fin N) (v : Space N) :
    expval (singlet i j) v = ‖singlet i j v‖^2 := by
  have he : ⟪singlet i j v,singlet i j v⟫_ℂ = ⟪v,singlet i j (singlet i j v)⟫_ℂ :=
    (singlet_rotational i j).symmetric v _
  rw [←mul_apply_eq_comp,singlet_idem] at he
  rw [expval,←he]
  exact (@norm_sq_eq_re_inner ℂ (Space N) _ _ _ _).symm

theorem singlet_norm (i j : Fin N) (v : Space N) : ‖singlet i j v‖ ≤ ‖v‖ := by
  rw [singlet_apply,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have hh := norm_sub_le v (permute (Equiv.swap i j) v)
  rw [(permute _).norm_map] at hh
  linarith

private def mask (i j : Fin N) (v : Space N) : Space N :=
  WithLp.toLp 2 (fun x => if x i=x j then 0 else v x)

private theorem mask_eq (i j : Fin N) (v : Space N) :
    singlet i j (mask i j v) = singlet i j v := by
  rw [singlet_apply,singlet_apply]
  congr 1
  apply PiLp.ext
  intro x
  simp only [PiLp.sub_apply,permute_apply,mask,Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  by_cases h : x i = x j
  · have hh : (fun k => x (Equiv.swap i j k)) = x := by
      funext k
      by_cases hi : k=i
      · subst k; simp [h]
      by_cases hj : k=j
      · subst k; simp [h]
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    rw [hh,ite_eq_left h,ite_eq_left h.symm,sub_self,sub_self]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

theorem singlet_down (i j : Fin N) (v : Space N) :
    expval (singlet i j) v ≤ ∑ x : Config N, (down i x+down j x)*‖v x‖^2 := by
  rw [singlet_form,←mask_eq i j v]
  apply (pow_le_pow_left₀ (norm_nonneg _) (singlet_norm _ _ _) 2).trans
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro x _
  change ‖if x i=x j then (0:ℂ) else v x‖^2 ≤ _
  cases hi : x i <;> cases hj : x j <;> simp [down,hi,hj]

theorem down_total (x : Config N) : ∑ i, down i x = (N:ℝ)/2 - SpinBath.bathCharge x/2 := by
  have hn : (N:ℝ)/2 = ∑ _i : Fin N, (1/2:ℝ) := by simp; ring
  rw [hn,SpinBath.bathCharge,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> norm_num [down,h]

theorem degree_sum (l r : Edge → Fin N) (J : Edge → ℝ) (x : Config N) :
    ∑ e, J e*(down (l e) x+down (r e) x) = ∑ i, degree l r J i * down i x := by
  simp only [degree,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
  apply Finset.sum_congr rfl
  intro e _
  simp [add_mul,Finset.sum_add_distrib,mul_add]

theorem down_bound {l r : Edge → Fin N} {J : Edge → ℝ} {B : ℝ}
    (hb : ∀ i, degree l r (fun e => max (J e) 0) i ≤ B) (v : Space N) :
    expval (network l r J) v ≤
      B * ∑ x : Config N, ((N:ℝ)/2-SpinBath.bathCharge x/2)*‖v x‖^2 := by
  rw [network_form]
  calc
    _ ≤ ∑ e, max (J e) 0 * ∑ x : Config N, (down (l e) x+down (r e) x)*‖v x‖^2 := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul (le_max_left _ _) (singlet_down _ _ _)
        (by rw [singlet_form]; positivity) (le_max_right _ _)
    _ = ∑ x : Config N, (∑ i, degree l r (fun e => max (J e) 0) i * down i x)*‖v x‖^2 := by
      simp only [←degree_sum,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [← down_total,←mul_assoc,Finset.mul_sum]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hb i) (by unfold down; split <;> norm_num)

end Squeezing.GraphSpin
