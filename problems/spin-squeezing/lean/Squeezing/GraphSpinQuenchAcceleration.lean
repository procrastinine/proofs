module

public import Squeezing.GraphSpinQuenchPolarized

@[expose] public section

/-!
# The backtracking term and three distinct flips
-/

noncomputable section
namespace Squeezing.GraphSpin.Quench
open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
  GraphDynamics Conjecture GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Complex (I)
open Sharp (bilinear)
open WeightedTorque (spin_total)

variable {N : ℕ} {T U D : Mat N} {A B : Single} {i j k : Fin N}

/-- A path of two bonds contributes a genuine three-flip term only
when the endpoints are distinct. -/
def face (i j k : Fin N) : Space N :=
  if i ≠ j ∧ j ≠ k ∧ i ≠ k then site Y i (site Y j (site Y k (plusX N))) else 0

def triple (D : Mat N) : Space N :=
  ∑ i, ∑ j, ∑ k, ((D i j:ℂ)*(D j k:ℂ)) • face i j k

def curvature (T D : Mat N) (i : Fin N) : ℝ :=
  (∑ j, T i j * degree D j) - degree T i * degree D i - rowSq D i

theorem off_apply (A B : Single) (h : i ≠ j) (v : Space N) :
    site A i (site B j v) = site B j (site A i v) := by
  rw [←mul_apply_eq_comp,(sites_commute A B h).eq,mul_apply_eq_comp]

theorem path_off (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (-I) • site Z i (site Y j (site Y k (plusX N))) = face i j k := by
  rw [off_apply Z Y hij,off_up Z hik,z_up,map_smul,map_smul,smul_smul,neg_mul I I,
    Complex.I_mul_I,neg_neg,one_smul,face,ite_eq_left (And.intro hij (And.intro hjk hik)),
    off_apply Y Y hij,off_apply Y Y hik]

theorem path_back (hij : i ≠ j) :
    (-I) • site Z i (site Y j (site Y i (plusX N))) =
      (-(1/4):ℂ) • site Y j (plusX N) := by
  rw [off_apply Z Y hij,zy_up,map_smul,smul_smul,neg_mul_neg,←mul_div_assoc,
    Complex.I_mul_I,neg_div]

theorem path_value (hd : ∀ i, D i i = 0) (i j k : Fin N) :
    ((D i j:ℂ)*(D j k:ℂ)) • ((-I) • site Z i (site Y j (site Y k (plusX N)))) =
      (if k=i then (-((D i j:ℂ)*(D j i:ℂ))/4) • site Y j (plusX N) else 0) +
        ((D i j:ℂ)*(D j k:ℂ)) • face i j k := by
  by_cases hij : i=j
  · subst j
    simp [hd]
  by_cases hjk : j=k
  · subst k
    simp [hd,Ne.symm hij]
  by_cases hik : i=k
  · subst k
    rw [path_back hij,ite_eq_left rfl,face,ite_eq_right (fun hx => hx.2.2 rfl),
      smul_zero,add_zero]
    module
  rw [ite_eq_right (Ne.symm hik),zero_add,path_off hij hjk hik]

namespace Bonds
variable (h : Bonds T U)
include h

theorem middle (i j : Fin N) :
    ((T-U) i j:ℂ) • site Z i (flow T U (site X j) (plusX N)) =
      (-(((T-U) j i:ℂ)^2)/4) • site Y j (plusX N) +
        ∑ k, (((T-U) i j:ℂ)*((T-U) j k:ℂ)) • face i j k := by
  rw [h.site_x_up,row,sum_apply]
  simp only [smul_apply,map_sum,map_smul,smul_sum]
  have he (k : Fin N) :
      ((T-U) i j:ℂ) • (-I) • ((T-U) j k:ℂ) • site Z i (site Y j (site Y k (plusX N))) =
        (((T-U) i j:ℂ)*((T-U) j k:ℂ)) •
          ((-I) • site Z i (site Y j (site Y k (plusX N)))) := by module
  simp_rw [he,path_value h.hollow]
  rw [sum_add_distrib]
  congr 1
  rw [sum_ite_eq',ite_eq_left (mem_univ _),h.symm.apply j i,sq]

theorem recoil :
    ∑ i, ∑ j, ((T-U) i j:ℂ) • site Z i (flow T U (site X j) (plusX N)) =
      -(1/4:ℂ) • row Y (rowSq (T-U)) (plusX N) + triple (T-U) := by
  simp_rw [h.middle]
  rw [triple]
  simp only [sum_add_distrib]
  congr 1
  rw [sum_comm,row,sum_apply,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_smul,smul_apply,rowSq,Complex.ofReal_sum,smul_smul,←sum_div,
    sum_neg_distrib]
  congr 1
  simp only [Complex.ofReal_pow]
  ring

theorem drive (D : Mat N) :
    ∑ i, ∑ j, (D i j:ℂ) • flow T U (site Z i) (site X j (plusX N)) =
      (1/4:ℂ) • row Y (fun i => (∑ j, T i j * degree D j) - degree T i * degree D i)
        (plusX N) := by
  have he (i : Fin N) :
      ∑ j, (D i j:ℂ) • flow T U (site Z i) (site X j (plusX N)) =
        (1/4:ℂ) • ((degree D i:ℂ) • row Y (T i) (plusX N) -
          ((degree T i:ℂ)*(degree D i:ℂ)) • site Y i (plusX N)) := by
    simp only [x_up,map_smul,h.site_z_up,←sum_smul]
    simp only [degree,Complex.ofReal_sum]
    module
  simp_rw [he]
  rw [←smul_sum,sum_sub_distrib,row,sum_apply]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,
    smul_apply,sub_smul,←sum_sub_distrib]
  congr 1
  rw [sum_sub_distrib,sum_sub_distrib]
  congr 1
  simp only [row,sum_apply,smul_apply,smul_sum,sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.planar.apply i j]; module

theorem acceleration :
    flow T U (flow T U (jy N)) (plusX N) =
      (1/4:ℂ) • row Y (curvature T (T-U)) (plusX N) + triple (T-U) := by
  rw [h.collective_y,flow_bilinear]
  simp only [sum_apply,smul_apply,add_apply,mul_apply_eq_comp,smul_add,sum_add_distrib]
  rw [h.drive,h.recoil,←add_assoc]
  congr 1
  simp only [curvature,row,sum_apply,smul_apply,Complex.ofReal_sub,sub_smul,
    sum_sub_distrib]
  module

end Bonds

end Squeezing.GraphSpin.Quench
