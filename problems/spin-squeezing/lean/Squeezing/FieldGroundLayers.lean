module

public import Squeezing.FieldGroundResponse

@[expose] public section

/-!
# Spin matrices on the two reflected layers

The halves contain n qubits each. Reflection interchanges corresponding
sites, reverses the computational basis on the second layer and takes
complex conjugates. Thus X and Y are unchanged and Z reverses sign.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers
open Ward GuardHilbert ChainOperators Exchange Conjecture SpinTraces OAT Parity HybridCasimir
  CollectiveTraces
open scoped InnerProductSpace

variable {n : ℕ}

def first (i : Fin n) : Fin (n+n) := Fin.castAdd n i
def second (i : Fin n) : Fin (n+n) := Fin.natAdd n i

def halves (n : ℕ) : Halves (Space (n+n)) (Space n) :=
  qubitHalves ((Fin.appendEquiv n n).symm.trans
    (Equiv.prodCongr (Equiv.refl (Config n)) (bitFlip n)))

def leftBits (z : Config (n+n)) : Config n := fun i => z (first i)
def rightBits (z : Config (n+n)) : Config n := fun i => !(z (second i))

theorem pair_at (u v : Space n) (z : Config (n+n)) :
    (halves n).pair u v z = u (leftBits z)*star (v (rightBits z)) := rfl

theorem pair_neg (u v : Space n) : (halves n).pair u (-v) = -(halves n).pair u v := by
  apply PiLp.ext
  intro z
  simp [pair_at]

theorem disjoint (i j : Fin n) : first i ≠ second j := by
  intro h
  have he := congrArg Fin.val h
  simp [first,second] at he
  omega

theorem left_update (z : Config (n+n)) (i : Fin n) (b : Bool) :
    leftBits (Function.update z (first i) b) = Function.update (leftBits z) i b ∧
    rightBits (Function.update z (first i) b) = rightBits z := by
  constructor
  · funext j
    by_cases h : j=i
    · subst j
      simp [leftBits]
    have h' : first j ≠ first i := fun e => h (Fin.ext (congrArg (fun k : Fin (n+n) => k.val) e))
    simp [leftBits,Function.update_of_ne h',Function.update_of_ne h]
  funext j
  simp [rightBits,Function.update_of_ne (Ne.symm (disjoint i j))]

theorem right_update (z : Config (n+n)) (i : Fin n) (b : Bool) :
    leftBits (Function.update z (second i) b) = leftBits z ∧
    rightBits (Function.update z (second i) b) = Function.update (rightBits z) i (!b) := by
  constructor
  · funext j
    simp [leftBits,Function.update_of_ne (disjoint j i)]
  funext j
  by_cases h : j=i
  · subst j
    simp [rightBits]
  have h' : second j ≠ second i := by
    intro e
    have he := congrArg Fin.val e
    apply h
    ext
    simpa [second] using he
  simp [rightBits,Function.update_of_ne h',Function.update_of_ne h]

theorem left_site (A : Single) (i : Fin n) (u v : Space n) :
    localOp A (first i) ((halves n).pair u v) = (halves n).pair (localOp A i u) v := by
  apply PiLp.ext
  intro z
  rw [localOp_apply,pair_at,localOp_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pair_at,(left_update z i b).1,(left_update z i b).2,mul_assoc]
  rfl

def mirror (A : Single) : Single := fun i j => star (A (!i) (!j))

theorem right_site (A : Single) (i : Fin n) (u v : Space n) :
    localOp A (second i) ((halves n).pair u v) = (halves n).pair u (localOp (mirror A) i v) := by
  apply PiLp.ext
  intro z
  rw [localOp_apply,pair_at,localOp_apply,Fintype.sum_bool,Fintype.sum_bool]
  simp only [pair_at,(right_update z i true).1,(right_update z i true).2,
    (right_update z i false).1,(right_update z i false).2,star_add,star_mul,mirror,
    star_star,Bool.not_true,Bool.not_false]
  rw [show rightBits z i = !(z (second i)) from rfl,Bool.not_not]
  ring

theorem mirror_x : mirror X = X := by
  funext i j
  cases i <;> cases j <;> simp [mirror,X]

theorem mirror_y : mirror Y = Y := by
  funext i j
  cases i <;> cases j <;> simp [mirror,Y,sign]

theorem mirror_z (i : Fin n) : localOp (mirror Z) i = -localOp Z i := by
  have h (a b : Bool) : mirror Z a b = - Z a b := by
    cases a <;> cases b <;> simp [mirror,Z,sign]
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro z
  simp [h,Finset.sum_neg_distrib]

theorem right_x (i : Fin n) (u v : Space n) :
    localOp X (second i) ((halves n).pair u v) = (halves n).pair u (localOp X i v) := by
  rw [right_site,mirror_x]

theorem right_y (i : Fin n) (u v : Space n) :
    localOp Y (second i) ((halves n).pair u v) = (halves n).pair u (localOp Y i v) := by
  rw [right_site,mirror_y]

theorem right_z (i : Fin n) (u v : Space n) :
    localOp Z (second i) ((halves n).pair u v) = -(halves n).pair u (localOp Z i v) := by
  rw [right_site,mirror_z,neg_apply,pair_neg]

theorem sum_halves {M : Type*} [AddCommMonoid M] (f : Fin (n+n) → M) :
    ∑ i, f i = (∑ i, f (first i)) + ∑ i, f (second i) := Fin.sum_univ_add f

theorem planar_element (x y u v : Space n) :
    inner ℂ ((halves n).pair x y) (jx (n+n) ((halves n).pair u v)) =
      inner ℂ x (jx n u)*inner ℂ v y + inner ℂ x u*star (inner ℂ y (jx n v)) := by
  rw [x_halfSpin,x_halfSpin,halfSpin,halfSpin,sumLocal,sumLocal,sum_halves]
  simp only [smul_apply,add_apply,sum_apply,inner_smul_right,inner_add_right,
    inner_sum,left_site,right_x,Halves.product,star_mul,star_sum,←Finset.sum_mul,
    ←Finset.mul_sum,Complex.star_def,inner_conj_symm,map_div₀,map_one,map_ofNat]
  ring

theorem charge_element (x y u v : Space n) :
    (halves n).elementRe (jz (n+n)) x y u v =
      ∑ i, 1/2 * (inner ℂ x (localOp Z i u)*inner ℂ v y -
        inner ℂ x u*star (inner ℂ y (localOp Z i v))).re := by
  rw [Halves.elementRe,z_halfSpin,halfSpin,sumLocal,sum_halves]
  simp only [smul_apply,add_apply,sum_apply,inner_smul_right,inner_sub_right,inner_sum,
    left_site,right_z,Halves.product,Finset.sum_neg_distrib,←sub_eq_add_neg,
    ←Finset.sum_sub_distrib,Finset.mul_sum,Complex.star_def,inner_conj_symm,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Complex.ofReal_ofNat,←Complex.ofReal_one,←Complex.ofReal_div,Complex.re_ofReal_mul]

end Squeezing.FieldGround.Layers
