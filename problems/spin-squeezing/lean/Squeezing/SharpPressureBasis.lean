module

public import Squeezing.SharpPressureEntropy
public import Squeezing.SharpPressureClassical
public import Squeezing.GraphEnergyMeanEntropy
public import Squeezing.HybridProduct

@[expose] public section

/-!
# A measurement with a separate Pauli axis at every site
-/

noncomputable section
namespace Squeezing.SharpPressure

open ChainOperators GuardHilbert GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField
open HybridCasimir HybridGibbs Mixed SpinTraces OAT ThermalQuench Exchange
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {A : Single}

def phased (z : ℂ) (s t : Bool) :=
  (if t then 1 else z) * HybridProduct.amp s t

theorem phased_inner {z : ℂ} (hz : z * star z = 1) (s t : Bool) :
    (∑ x, phased z t x * star (phased z s x)) = if s=t then 1 else 0 := by
  have hh (x : Bool) : phased z t x * star (phased z s x) =
      HybridProduct.amp t x * star (HybridProduct.amp s x) := by
    unfold phased
    cases x
    · simp only [Bool.false_eq_true,↓reduceIte,star_mul]
      linear_combination HybridProduct.amp t false * star (HybridProduct.amp s false)*hz
    simp
  simp_rw [hh]
  have h : ((Real.sqrt 2 : ℝ):ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  cases s <;> cases t <;> simp [HybridProduct.amp,basisPhase,sgn] <;>
    field_simp <;> first | ring1 | linear_combination -h

theorem one_site (h : Axis A) :
    ∃ u : Bool → Bool → ℂ, (∀ s t, (∑ x, u t x * star (u s x)) = if s=t then 1 else 0) ∧
      ∀ s x, (∑ y, A x y*u s y) = (sgn s:ℂ)*u s x := by
  rcases h with rfl | rfl | rfl
  · refine ⟨phased 1,phased_inner (by simp),?_⟩
    intro s x
    cases s <;> cases x <;> norm_num [phased,HybridProduct.amp,basisPhase,sgn,X,div_eq_mul_inv]
  · refine ⟨phased Complex.I,phased_inner (by simp),?_⟩
    intro s x
    cases s <;> cases x <;>
      norm_num [phased,HybridProduct.amp,basisPhase,sgn,Y,sign,div_eq_mul_inv,←mul_assoc]
  refine ⟨fun s x => if s=x then 1 else 0,?_,?_⟩
  · intro s t
    cases s <;> cases t <;> simp
  intro s x
  cases s <;> cases x <;> simp [Z,sgn,sign]

def productVector (u : Fin N → Bool → Bool → ℂ) (z : Config N) : Space N :=
  WithLp.toLp 2 (fun x => ∏ i, u i (z i) (x i))

theorem local_vector {u : Fin N → Bool → Bool → ℂ}
    (z : Config N) (i : Fin N) (h : ∀ s x, (∑ y, A x y*u i s y) = (sgn s:ℂ)*u i s x) :
    localOp A i (productVector u z) = (sgn (z i):ℂ) • productVector u z := by
  have he (x : Config N) :
      productVector u z x = u i (z i) (x i) * ∏ j ∈ univ.erase i, u j (z j) (x j) :=
    (mul_prod_erase univ (fun j => u j (z j) (x j)) (mem_univ i)).symm
  apply PiLp.ext
  intro x
  have hh (y : Bool) : productVector u z (Function.update x i y) =
      u i (z i) y * ∏ j ∈ univ.erase i, u j (z j) (x j) := by
    rw [he,Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  change (∑ y, A (x i) y * productVector u z (Function.update x i y)) =
    (sgn (z i):ℂ) * productVector u z x
  simp only [hh,he x,←mul_assoc,←sum_mul,h]

theorem axes_basis {A : Fin N → Single} (ha : ∀ i, Axis (A i)) :
    ∃ b : OrthonormalBasis (Config N) ℂ (Space N),
      ∀ z i, localOp (A i) i (b z) = (sgn (z i):ℂ) • b z := by
  classical
  choose u hu hv using fun i => one_site (ha i)
  have hon : Orthonormal ℂ (productVector u) := by
    apply orthonormal_iff_ite.mpr
    intro z y
    rw [PiLp.inner_apply]
    change (∑ x : Config N, (∏ i, u i (y i) (x i)) * star (∏ i, u i (z i) (x i))) = _
    simp_rw [star_prod,←prod_mul_distrib]
    rw [←Fintype.prod_sum (fun (i : Fin N) (v : Bool) => u i (y i) v * star (u i (z i) v))]
    simp_rw [hu]
    rw [Fintype.prod_ite_zero]
    simp [funext_iff]
  have hd : Fintype.card (Config N) = Module.finrank ℂ (Space N) := by
    simp [Space,finrank_euclideanSpace]
  have hsp := (basisOfOrthonormalOfCardEqFinrank hon hd).span_eq
  rw [coe_basisOfOrthonormalOfCardEqFinrank] at hsp
  refine ⟨OrthonormalBasis.mk hon hsp.ge,fun z i => ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact local_vector z i (hv i)

end Squeezing.SharpPressure
