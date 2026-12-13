module

public import Squeezing.FieldGroundLayers

@[expose] public section

/-!
# An arbitrary graph of spin-half XXZ bonds

A bond of strengths r and d has physical coefficients −r on XX and YY
and d on ZZ. Its contribution to the uniform X double commutator depends
only on the anisotropy r+d, since the rotational part commutes with X.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinTraces OAT Parity
  HybridCasimir HybridCap HybridQuench
open scoped InnerProductSpace

variable {n : ℕ}

def axialBond (i j : Fin n) (t : ℝ) : Op n :=
  ((t/4:ℝ):ℂ) • (localOp Z i * localOp Z j)

def bond (i j : Fin n) (r d : ℝ) : Op n :=
  ((-r/4:ℝ):ℂ) • dotOp i j + axialBond i j (r+d)

theorem dot_rotational (i j : Fin n) : Rotational (dotOp i j) := by
  have hI : Rotational (1 : Op n) :=
    ⟨fun _ _ => rfl,Commute.one_left _,Commute.one_left _,Commute.one_left _⟩
  by_cases h : i=j
  · subst j
    have ht : dotOp i i = ((3:ℝ):ℂ) • (1:Op n) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [pauli_same,smul_apply,one_apply_eq_self,Complex.ofReal_ofNat]
    rw [ht]
    exact hI.scalar _
  have ht : dotOp i j = 1 + ((-2:ℝ):ℂ) • bondDefect i j := by
    apply ContinuousLinearMap.ext
    intro v
    rw [pauli_pair i j h,bondDefect,add_apply,smul_apply,sub_apply,one_apply_eq_self]
    change (2:ℂ) • permute (Equiv.swap i j) v - v =
      v + ((-2:ℝ):ℂ) • (v - permute (Equiv.swap i j) v)
    push_cast
    module
  rw [ht]
  exact hI.add ((bondDefect_rotational i j).scalar _)

theorem z_diagonal (i : Fin n) : localOp Z i = diagonal (fun x => sign (x i)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  have he := Function.update_eq_self i x
  rw [localOp_apply,Fintype.sum_bool,diagonal_apply]
  cases h : x i <;> rw [h] at he <;> simp [Z,he]

theorem axial_diagonal (i j : Fin n) (t : ℝ) :
    axialBond i j t = diagonal (fun x => ((t/4:ℝ):ℂ)*sign (x i)*sign (x j)) := by
  rw [axialBond,z_diagonal,z_diagonal]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  change ((t/4:ℝ):ℂ)*(sign (x i)*(sign (x j)*v x)) = _ * v x
  ring

theorem bond_symmetric (i j : Fin n) (r d : ℝ) : (bond i j r d).toLinearMap.IsSymmetric := by
  rw [bond,axial_diagonal]
  apply ((dot_rotational i j).symmetric.smul (Complex.conj_ofReal (-r/4))).add
  exact diagonal_symmetric _ (fun x => by cases hi : x i <;> cases hj : x j <;> simp [sign])

theorem bond_charge (i j : Fin n) (r d : ℝ) : Commute (bond i j r d) (jz n) := by
  rw [bond,axial_diagonal]
  apply (commute_scalar (dot_rotational i j).z _).add_left
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  exact mul_left_comm ..

theorem axial_norm (i j : Fin n) (t : ℝ) : ‖axialBond i j t‖ ≤ |t|/4 := by
  rw [axial_diagonal]
  apply diagonal_norm _ _ (by positivity)
  intro x
  have hs (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]
  rw [norm_mul,norm_mul,hs,hs,mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div]
  norm_num

theorem commute_x (i j : Fin n) : Commute (sx i) (sx j) := by
  by_cases h : i=j
  · rw [h]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  change (1/2:ℂ)*(1/2*v (flip j (flip i x))) = (1/2:ℂ)*(1/2*v (flip i (flip j x)))
  have hflip : flip j (flip i x) = flip i (flip j x) := by
    funext k
    by_cases hi : k=i
    · subst k
      simp [ChainOperators.flip,h]
    by_cases hj : k=j
    · subst k
      simp [ChainOperators.flip,Ne.symm h]
    simp [ChainOperators.flip,hi,hj]
  rw [hflip]

theorem axial_local (i j k : Fin n) (t : ℝ) (hi : k ≠ i) (hj : k ≠ j) :
    Commute (sx k) (axialBond i j t) := by
  rw [axial_diagonal]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  change (1/2:ℂ)*(((t/4:ℝ):ℂ)*sign (flip k x i)*sign (flip k x j)*v (flip k x)) =
    ((t/4:ℝ):ℂ)*sign (x i)*sign (x j)*(1/2*v (flip k x))
  rw [show flip k x i = x i by simp [ChainOperators.flip,Ne.symm hi],
    show flip k x j = x j by simp [ChainOperators.flip,Ne.symm hj]]
  ring

variable {ι : Type*} [Fintype ι] (l r : ι → Fin n) (p d : ι → ℝ)

def graph : Op n := ∑ i, bond (l i) (r i) (p i) (d i)

theorem graph_symmetric : (graph l r p d).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℂ (graph l r p d v) w = inner ℂ v (graph l r p d w)
  rw [graph,sum_apply,sum_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun i _ => bond_symmetric (l i) (r i) (p i) (d i) v w

theorem graph_charge : Commute (graph l r p d) (jz n) := by
  change graph l r p d * jz n = jz n * graph l r p d
  rw [graph,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (bond_charge (l i) (r i) (p i) (d i)).eq

theorem graph_bound :
    ‖comm (jx n) (comm (graph l r p d) (jx n))‖ ≤ ∑ i, |p i+d i| := by
  let A (i : ι) := axialBond (l i) (r i) (p i+d i)
  let B (i : ι) := ((-p i/4:ℝ):ℂ) • dotOp (l i) (r i)
  have hc : Commute (∑ i, B i) (jx n) := by
    change (∑ i, B i) * jx n = jx n * (∑ i, B i)
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (commute_scalar (dot_rotational (l i) (r i)).x ((-p i/4:ℝ):ℂ)).eq
  have hG : graph l r p d = ∑ i, B i + ∑ i, A i := Finset.sum_add_distrib
  have he : comm (graph l r p d) (jx n) = comm (∑ i, A i) (jx n) := by
    rw [hG]
    change (∑ i, B i + ∑ i, A i)*jx n - jx n*(∑ i, B i + ∑ i, A i) =
      (∑ i, A i)*jx n - jx n*(∑ i, A i)
    rw [add_mul,mul_add,hc.eq]
    abel
  rw [he]
  let S (i : ι) : Finset (Fin n) := {l i,r i}
  have hloc (i : ι) (k : Fin n) (hk : k ∉ S i) : Commute (sx k) (A i) := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    exact axial_local _ _ _ _ hk.1 hk.2
  have hsize (i : ι) : (S i).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  refine (TowerEnergy.weighted_locality (fun i : Fin n => sx i) A S
    (fun i j _ => commute_x i j) (fun i => (sx_norm i).le) hloc).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have h₂ : ((S i).card:ℝ) ≤ 2 := by exact_mod_cast hsize i
  have hv := mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 2)
    (axial_norm (l i) (r i) (p i+d i)) (norm_nonneg _) (by positivity)
  linarith only [hv]

end Squeezing.FieldGround.Layers
