module

public import Squeezing.FieldGroundChiralGraph

@[expose] public section

/-!
# Local form of the phase-modified exchange

A bond exchanges opposite spins with conjugate phases in the two
directions. It acts trivially on parallel spins after the subtraction
from the identity. The phase can be written using only the endpoint
occupations, so the transverse double commutator is extensive when
the sum of the absolute interaction strengths is extensive.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange ChargeWave Conjecture HybridCasimir
  HybridQuench ChargeTorque HybridGibbs
open scoped InnerProductSpace

variable {N : ℕ} (b : Fin N → Bool) (θ : ℝ)

/-- Difference of rotation angles along a directed edge. -/
def bondAngle (i j : Fin N) : ℝ :=
  (if b i then θ else -θ) - (if b j then θ else -θ)

def occupation (x : Config N) (i : Fin N) : ℝ := if x i then 1 else 0

theorem angles_swap (i j : Fin N) (x : Config N) :
    angles b θ x - angles b θ (fun k => x (Equiv.swap i j k)) =
      bondAngle b θ i j * (occupation x i - occupation x j) := by
  by_cases h : i = j
  · subst j
    simp
  unfold angles
  rw [←Finset.sum_sub_distrib]
  rw [←Finset.sum_subset (Finset.subset_univ ({i,j}:Finset (Fin N))) (by
    intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp only [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2,sub_self])]
  rw [Finset.sum_insert (by simp [h]), Finset.sum_singleton]
  simp only [Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  cases hi : x i <;> cases hj : x j <;> simp [bondAngle,occupation,hi,hj] <;> ring

def phaseSwap (i j : Fin N) : Op N :=
  dressed (angles b θ) (permutation (Equiv.swap i j))

theorem phaseSwap_apply (i j : Fin N) (v : Space N) (x : Config N) :
    phaseSwap b θ i j v x =
      phase (bondAngle b θ i j * (occupation x i - occupation x j)) *
      v (fun k => x (Equiv.swap i j k)) := by
  let y := fun k => x (Equiv.swap i j k)
  change phase (angles b θ x) * (phase (-angles b θ y) * v y) = _
  rw [←mul_assoc,←phase_add,←sub_eq_add_neg]
  unfold y
  rw [angles_swap]

theorem phaseSwap_norm (i j : Fin N) (v : Space N) :
    ‖phaseSwap b θ i j v‖ = ‖v‖ := by
  rw [phaseSwap,dressed_apply,gauge_norm]
  change ‖permute (Equiv.swap i j) (gauge (-angles b θ) v)‖ = ‖v‖
  rw [LinearIsometryEquiv.norm_map,gauge_norm]

theorem phaseSwap_local (i j k : Fin N) (hi : k ≠ i) (hj : k ≠ j) :
    Commute (transverseSite k 1 0) (phaseSwap b θ i j) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  let y := fun t => x (Equiv.swap i j t)
  have hz : z y k = z x k := by simp [z,y,Equiv.swap_apply_of_ne_of_ne hi hj]
  have hflip : ChainOperators.flip k y =
      fun t => ChainOperators.flip k x (Equiv.swap i j t) := by
    funext t
    have hp : Equiv.swap i j t = k ↔ t = k := by
      conv_lhs => rhs; rw [← Equiv.swap_apply_of_ne_of_ne hi hj]
      exact (Equiv.swap i j).injective.eq_iff
    simp [y,ChainOperators.flip,hp]
  have h₁ : occupation (ChainOperators.flip k x) i = occupation x i := by
    simp [occupation,ChainOperators.flip,Ne.symm hi]
  have h₂ : occupation (ChainOperators.flip k x) j = occupation x j := by
    simp [occupation,ChainOperators.flip,Ne.symm hj]
  change transverseSite k 1 0 (phaseSwap b θ i j v) x =
    phaseSwap b θ i j (transverseSite k 1 0 v) x
  rw [local_y,phaseSwap_apply,phaseSwap_apply,local_y,h₁,h₂]
  unfold y at hz hflip
  rw [hz,hflip]
  ring

def phaseBond (i j : Fin N) (s : ℝ) : Op N :=
  (s:ℂ) • (1-phaseSwap b θ i j)

theorem phaseBond_norm (i j : Fin N) (s : ℝ) : ‖phaseBond b θ i j s‖ ≤ 2*|s| := by
  have hb : ‖(1:Op N)-phaseSwap b θ i j‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change ‖v - phaseSwap b θ i j v‖ ≤ _
    refine (norm_sub_le ..).trans_eq ?_
    rw [phaseSwap_norm,two_mul]
  rw [phaseBond,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm 2]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

variable {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N) (J : Edge → ℝ)

theorem chiral_bonds (a : ℝ) :
    chiral b θ (exchange l r J) a =
      system (∑ e, phaseBond b θ (l e) (r e) (J e)) a := by
  rw [chiral_split]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  rw [dressed_apply]
  simp only [exchange,phaseBond,phaseSwap,sum_apply,smul_apply,sub_apply,
    one_apply_eq_self,map_sum,map_smul,map_sub,gauge_inverse,dressed_apply]

theorem bonds_transverse {L : ℝ} (hL : ∑ e, |J e| ≤ L) :
    ‖comm (jy N) (comm (∑ e, phaseBond b θ (l e) (r e) (J e)) (jy N))‖ ≤ 8*L := by
  let S (e : Edge) : Finset (Fin N) := {l e,r e}
  let T (e : Edge) := phaseBond b θ (l e) (r e) (J e)
  have hsize (e : Edge) : (S e).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hlocal (e : Edge) (k : Fin N) (hk : k ∉ S e) :
      Commute (transverseSite k 1 0) (T e) := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    exact (commute_scalar ((Commute.one_left _).sub_left
      (phaseSwap_local b θ (l e) (r e) k hk.1 hk.2).symm) _).symm
  have hb : ∑ e, ‖T e‖ ≤ 2*L*1 := by
    rw [mul_one]
    refine (Finset.sum_le_sum fun e _ => phaseBond_norm b θ (l e) (r e) (J e)).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hL (by norm_num)
  have ht := TowerEnergy.extensive (fun i : Fin N => transverseSite i 1 0) T S 2 (2*L) 1
    (fun i j _ => commute_y i j) (fun i => transverseSite_norm i _ _ (by norm_num))
    hlocal hsize hb
  refine ht.trans_eq ?_
  norm_num
  ring

end Squeezing.FieldGround
