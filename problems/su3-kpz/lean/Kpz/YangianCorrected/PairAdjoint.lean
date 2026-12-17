import Kpz.YangianCorrected.SectorPencil
import Kpz.LaxFamily.WedgeInterchange
import Kpz.LaxFamily.WedgeSutherland

/-!
# Normalization of the two symmetric auxiliary spins
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}


section
variable {A : Type} [Ring A] [Algebra ℂ A] {R : GlRel A 2 s} {S : GlRel A 2 t}
variable (hc : ∀ i k l h, Commute (R.g i k) (S.g l h))
include hc

lemma ic_cross (a : Axis) :
    twist (generators R) (generators S) a = ⁅generators R a, icOm R.g S.g⁆ := by
  have he (i k l h) : ⁅R.g i k,S.g l h⁆ = 0 := sub_eq_zero.mpr (hc i k l h).eq
  have hf (i k l h) : ⁅R.g i k,R.g l h⁆ = (if k=l then R.g i h else 0) -
      (if h=i then R.g l k else 0) := R.comm _ _ _ _
  cases a <;>
    simp only [generators,twist,icOm,Fin.sum_univ_two,sub_lie,lie_add,lie_prod,he,hf] <;>
    simp [two_mul,add_mul,sub_mul,mul_sub] <;> abel

lemma total_comm (a : Axis) :
    Commute ((generators R + generators S) a) (icOm R.g S.g) := by
  have he (i k) : Commute (R.g i k + S.g i k) (icOm R.g S.g) :=
    (icOm_comm_add R.comm S.comm hc i k).symm
  cases a with
  | e => exact he _ _
  | f => exact he _ _
  | h =>
    rw [Pi.add_apply,generators,generators,sub_add_sub_comm]
    exact (he _ _).sub_left (he _ _)

end

def symA (s t : ℕ) := generators (LA2 2 s t)
def symB (s t : ℕ) := generators (LB2 2 s t)

def leftGen (s : ℕ) := generators (symRep 2 s)

lemma separated (s t : ℕ) (i k l h) :
    Commute ((LA2 2 s t).g i k) ((LB2 2 s t).g l h) := aux_site_comm _ _

lemma reg_eq (s t : ℕ) : symA s t = regSpin (SymIdx 2 t) s := by
  funext a
  cases a <;> simp [symA,regSpin,generators] <;> rfl

lemma site_eq (s t : ℕ) : symB s t = sitSpin s (leftGen t) := by
  funext a
  cases a <;> simp [symB,sitSpin,leftGen,generators] <;> rfl

lemma spins_separate (s t : ℕ) : Apart (symA s t) (symB s t) := by
  rw [reg_eq,site_eq]
  exact fun _ _ => sub_eq_zero.mpr (aux_site_comm _ _)

lemma left_star (s : ℕ) (a : Axis) :
    star (leftGen s a) = leftGen s (opp a) := by
  have he (i j : Fin 2) : star (symG (s:=s) i j) = symG j i := symRep_star _ _
  cases a <;> simp [leftGen,generators,opp,symRep_g,he]

end Kpz.Yangian.Corrected.Symmetric.Pair

