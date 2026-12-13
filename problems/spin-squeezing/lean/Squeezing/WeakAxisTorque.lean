module

public import Squeezing.WeakAxisConditioned
public import Squeezing.WeakAxisSpin

@[expose] public section

/-!
# Comparing the exact planar velocity to a uniform shear

Each of the two errors is a sum of axial spins conditioned on a
neighbor being reversed. The bound holds on every state, without a
spectral projection or a constraint on the total spin.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {b : ℕ} {g a h : ℝ} {v w : Space N}


open WeightedTorque (ad_left)

def planarCurrent (N : ℕ) [NeZero N] : Op N :=
  ∑ i : Fin N, (site X i * site Z (i+1) + site Z i * site X (i+1))

theorem raw_current (N : ℕ) [NeZero N] (g : ℝ) :
    torque (generator N g) (jy N) = (g:ℂ) • planarCurrent N := by
  have hy : ad (jy N) (kinetic N) = 0 := by
    rw [ad_eq,(invariant N).y.eq,sub_self]
  have hz (i : Fin N) : ad (jy N) (site Z i) = I • site X i := (site_relations i).yz
  have ha : ad (jy N) (axial N) = I • planarCurrent N := by
    simp only [axial,planarCurrent,map_sum,ad_mul,hz,
      GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_sum,smul_add]
  change I • ad (generator N g) (jy N) = _
  rw [ad_left,generator,map_add,hy,zero_add,map_smul,ha,smul_neg,
    smul_comm I (g:ℂ),smul_smul I I,Complex.I_mul_I,scale_neg]
  module

omit [NeZero N] in
theorem pair_current {i j : Fin N} (h : i ≠ j) (v : Space N) :
    (site X i * site Z j + site Z i * site X j) v =
      ((1/2:ℂ) • site Z i v + (1/2:ℂ) • site Z j v) -
        (site Z j (Radius.occ i v) + site Z i (Radius.occ j v)) := by
  rw [(sites_commute X Z h).eq,add_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  simp only [Radius.occ,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul]
  push_cast
  module

theorem current_eq (hn : 1 < N) (v : Space N) :
    planarCurrent N v = jz N v -
      ((∑ i : Fin N, site Z (i+1) (Radius.occ i v)) +
       (∑ i : Fin N, site Z (i-1) (Radius.occ i v))) := by
  have ht : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt hn
  have hz : (1:Fin N) ≠ 0 := Fin.ne_of_val_ne (by rw [ht,Fin.val_zero];decide)
  have hi (i : Fin N) : i ≠ i+1 := fun he =>
    hz (add_left_cancel (show i+1=i+0 from he.symm.trans (add_zero _).symm))
  have hu : ∑ i : Fin N, site Z (i+1) v = ∑ i, site Z i v :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => site Z i v)
  have hw : ∑ i : Fin N, site Z i (Radius.occ (i+1) v) =
      ∑ i : Fin N, site Z (i-1) (Radius.occ i v) := by
    simpa only [Equiv.coe_addRight,add_sub_cancel_right] using
      Equiv.sum_comp (Equiv.addRight 1) (fun i => site Z (i-1) (Radius.occ i v))
  rw [planarCurrent,sum_apply]
  have he (i : Fin N) := pair_current (hi i) v
  simp only [sum_apply,he,sum_sub_distrib,
    sum_add_distrib,←smul_sum,hu,hw,z_halfSpin,Radius.site_sum]
  module

theorem torque_bound (hn : 1 < N) (hg : 0 ≤ g) (v : Space N) :
    ‖torque (generator N g) (jy N) v - (g:ℂ) • jz N v‖ ≤ g * ‖count N v‖ := by
  have ht : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt hn
  have hz : (1:Fin N) ≠ 0 := Fin.ne_of_val_ne (by rw [ht,Fin.val_zero];decide)
  have hi (i : Fin N) : i ≠ i+1 := fun he =>
    hz (add_left_cancel (show i+1=i+0 from he.symm.trans (add_zero _).symm))
  have hj (i : Fin N) : i ≠ i-1 := fun he => hi i ((eq_sub_iff_add_eq.mp he).symm)
  rw [raw_current,smul_apply,←smul_sub,current_eq hn,sub_right_comm,sub_self,
    zero_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg,norm_neg]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hg
  linarith only [Conditioned.controlled (fun i => i+1) hi v,
    Conditioned.controlled (fun i => i-1) hj v]

end Squeezing.WeakAxis
