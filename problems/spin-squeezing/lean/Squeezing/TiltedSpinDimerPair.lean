module

public import Squeezing.TiltedSpinDimerTensor

@[expose] public section

/-!
# Exact partition function of the two-spin cell

The parallel states have charges ±1. Of the two zero-charge vectors,
the symmetric one has zero exchange energy and the antisymmetric one
has energy κ.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

namespace Dimer
open QuarticThermal.Spectator Exchange
open NormedSpace (exp)

variable {n d : ℕ} {κ h x : ℝ}

def interchange : Op 2 := HybridQuench.permutation (Equiv.swap (0:Fin 2) 1)

theorem interchange_sq (v : Space 2) : interchange (interchange v) = v := by
  apply PiLp.ext
  intro x
  change v (fun i => x (Equiv.swap 0 1 (Equiv.swap 0 1 i))) = v x
  simp [Equiv.swap_apply_self]

theorem vector_formula (κ h β : ℝ) (u : Space 2) (z : ℂ) (hz : jz 2 u = z • u) :
    exp ((-β:ℂ) • energy 1 κ h) u =
      (Complex.exp (β*h*z)/2) • ((u+interchange u) +
        (Real.exp (-β*κ):ℂ) • (u-interchange u)) := by
  have hs : jz 2 (interchange u) = z • interchange u := by
    have hh : interchange (jz 2 u) = jz 2 (interchange u) :=
      permute_charge (Equiv.swap 0 1) u
    rw [←hh,hz,map_smul]
  have hu (w : Space 2) : bonds 1 κ w = ((κ/2:ℝ):ℂ) • (w - interchange w) := by
    rw [bonds_one,smul_apply,pair,sub_apply,one_apply_eq_self]
    rfl
  let A := (-β:ℂ) • energy 1 κ h
  have hp : A (u+interchange u) = ((β:ℂ)*h*z) • (u+interchange u) := by
    unfold A
    rw [smul_apply,energy,sub_apply,hu,smul_apply,
      map_add interchange,interchange_sq,map_add,hz,hs]
    push_cast
    module
  have hm : A (u-interchange u) = ((β:ℂ)*h*z + (-β:ℂ)*κ) • (u-interchange u) := by
    unfold A
    rw [smul_apply,energy,sub_apply,hu,smul_apply,
      map_sub interchange,interchange_sq,map_sub,hz,hs]
    push_cast
    module
  have he : exp A u = (1/2:ℂ) • (exp A (u+interchange u)+exp A (u-interchange u)) := by
    rw [map_add,map_sub]
    module
  change exp A u = _
  rw [he,exp_eigen _ _ _ hp,exp_eigen _ _ _ hm,Complex.exp_add,Complex.ofReal_exp]
  push_cast
  module

def level (x : Config 2) : ℝ :=
  (if x 0 then 1/2 else -1/2) + (if x 1 then 1/2 else -1/2)

theorem pair_diagonal (κ h β : ℝ) (x : Config 2) :
    (exp ((-β:ℂ) • energy 1 κ h) (EuclideanSpace.single x 1)) x =
      ((Real.exp (β*h*level x) * (if x 0 = x 1 then 1 else (1+Real.exp (-β*κ))/2):ℝ):ℂ) := by
  have hz : jz 2 (EuclideanSpace.single x 1) = (level x:ℂ) • EuclideanSpace.single x 1 := by
    rw [jz,diagonal_basis]
    congr 1
    cases hx : x 0 <;> cases hy : x 1 <;> simp [level,Fin.sum_univ_two,z,hx,hy]
  have hi : interchange (EuclideanSpace.single x 1) x = if x 0 = x 1 then 1 else 0 := by
    change EuclideanSpace.single x (1:ℂ) (fun j => x (Equiv.swap 0 1 j)) = _
    have hc : (fun j => x (Equiv.swap 0 1 j)) = x ↔ x 0 = x 1 := by
      constructor
      · intro hf
        simpa using congrFun hf 1
      intro hx
      funext j
      fin_cases j <;> simp [hx]
    simp [hc]
  rw [vector_formula _ _ _ _ _ hz,PiLp.smul_apply,PiLp.add_apply,PiLp.add_apply,
    PiLp.smul_apply,PiLp.sub_apply,hi]
  have hv : EuclideanSpace.single x (1:ℂ) x = 1 := by simp
  simp only [smul_eq_mul,hv]
  split_ifs <;> push_cast <;> ring

def shift (β κ : ℝ) := 1 + Real.exp (-β*κ)
def cell (d x : ℝ) := d + 2*Real.cosh x

theorem partition_one (κ h β : ℝ) :
    partition (energy 1 κ h) β = cell (shift β κ) (β*h) := by
  change (∑ x : Config 2, (exp ((-β:ℂ) • energy 1 κ h) (EuclideanSpace.single x 1)) x).re = _
  simp only [pair_diagonal,Complex.re_sum,Complex.ofReal_re]
  rw [←Equiv.sum_comp (finTwoArrowEquiv Bool).symm,Fintype.sum_prod_type]
  have ht (y : Bool × Bool) : (finTwoArrowEquiv Bool).symm y 0 = y.1 := by
    exact congrArg Prod.fst ((finTwoArrowEquiv Bool).apply_symm_apply y)
  have hu (y : Bool × Bool) : (finTwoArrowEquiv Bool).symm y 1 = y.2 := by
    exact congrArg Prod.snd ((finTwoArrowEquiv Bool).apply_symm_apply y)
  simp only [Fintype.sum_bool,level,ht,hu]
  norm_num [cell,shift,Real.cosh_eq]
  ring

theorem logZ_eq (n : ℕ) (κ h β : ℝ) :
    logZ (energy n κ h) β = n * Real.log (cell (shift β κ) (β*h)) := by
  change Real.log (partition (energy n κ h) β) = _
  rw [partition_pow,partition_one,Real.log_pow]

end Dimer

end Squeezing.TiltedSpin
