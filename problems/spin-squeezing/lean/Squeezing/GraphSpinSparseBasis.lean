module

public import Squeezing.GraphSpinSparseProfile
public import Squeezing.GraphSpinSinglet
public import Squeezing.ProductEnergySpin

@[expose] public section

/-!
# The raising operator counts the sites of a reversed spin
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange TowerIdentity
open scoped InnerProductSpace

variable {N l k R : ℕ} {B : Mat N} {b : ℝ} {I J : Finset (Fin N)}

open ProductEnergy (raising)
variable {v : Space N} {x : Config N} {i : Fin N}

def reversed (x : Config N) := Finset.univ.filter fun i => x i = false

theorem reversed_mem : i ∈ reversed x ↔ x i = false := by simp [reversed]

theorem reversed_card (x : Config N) :
    ((reversed x).card:ℝ) = (N:ℝ)/2 - SpinBath.bathCharge x/2 := by
  rw [←down_total,reversed]
  have he (i : Fin N) : down i x = if x i = false then (1:ℝ) else 0 := by
    cases h : x i <;> simp [down,h]
  simp only [he,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem support (hq : jz N v = (spin N l:ℂ) • v) (hx : v x ≠ 0) :
    (reversed x).card = l := by
  have he : (∑ i,z x i)*v x = (spin N l:ℂ) * v x := congrArg (fun w : Space N => w x) hq
  rw [ChainPhase.z_sum] at he
  have hz : SpinBath.bathCharge x/2 = spin N l := by
    apply Complex.ofReal_injective
    push_cast
    exact mul_right_cancel₀ hx he
  have hh := reversed_card x
  rw [hz,spin] at hh
  exact_mod_cast (show ((reversed x).card:ℝ) = l by linarith only [hh])

theorem flip_reversed (h : x i = true) :
    reversed (flip i x) = insert i (reversed x) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [reversed_mem,ChainOperators.flip,h]
  simp [reversed_mem,ChainOperators.flip,hj]

def input (v : Space N) (x : Config N) (i : Fin N) := if x i then v (flip i x) else 0

theorem input_support (hq : jz N v = (spin N l:ℂ) • v) (hi : input v x i ≠ 0) :
    (reversed x).card + 1 = l := by
  cases h : x i with
  | false => simp [input,h] at hi
  | true =>
    simp only [input,h,ite_true] at hi
    have hh := support hq hi
    rw [flip_reversed h,Finset.card_insert_of_notMem (by simp [reversed_mem,h])] at hh
    exact hh

theorem coordinate_sum {ι : Type*} [Fintype ι] (f : ι → Space N) (x : Config N) :
    (∑ i, f i) x = ∑ i, f i x :=
  map_sum (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Config N => ℂ) x) f Finset.univ

theorem raising_apply (v : Space N) (x : Config N) :
    raising N v x = ∑ i, input v x i := by
  rw [raising,jy,jx,transverse,add_apply,smul_apply,sum_apply,sum_apply,PiLp.add_apply,
    PiLp.smul_apply,coordinate_sum,coordinate_sum,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (1/2:ℂ)*v (flip i x) + Complex.I*(z x i *
    (((0:ℝ):ℂ)*v x + (-((1:ℝ):ℂ)*Complex.I)*v (flip i x))) = _
  cases h : x i <;> norm_num [input,z,h]
  · linear_combination 1/2 * v (flip i x) * Complex.I_mul_I
  linear_combination -1/2 * v (flip i x) * Complex.I_mul_I

theorem input_norm (v : Space N) (i : Fin N) :
    ∑ x, ‖input v x i‖^2 = ∑ x : Config N, down i x * ‖v x‖^2 := by
  rw [←Equiv.sum_comp (flip i) (fun x => down i x * ‖v x‖^2)]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : x i <;> simp [input,down,ChainOperators.flip,h]

theorem input_sum (hq : jz N v = (spin N l:ℂ) • v) :
    ∑ x, ∑ i, ‖input v x i‖^2 = l * ‖v‖^2 := by
  rw [Finset.sum_comm]
  simp only [input_norm]
  rw [Finset.sum_comm,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [←Finset.sum_mul,down_total,←reversed_card]
  by_cases hx : v x = 0
  · simp [hx]
  rw [support hq hx]


end Squeezing.GraphSpin.Sparse
