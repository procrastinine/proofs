import Kpz.YangianCorrected.Fundamental
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Products of doublets over a commutative ring

A two by two matrix a over a commutative algebra acts on a product of
doublets by its tensor power. By Newton's identities this power is a
polynomial in the total powers, the sums over all positions of the powers
of a at one position. Hence it commutes with every map that commutes with
the total spin.
-/

noncomputable section
open Matrix Finset
open scoped IsMulCommutative
namespace Kpz.Yangian.Corrected.Spin
open Fundamental

variable {C : Type*} [CommRing C] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The tensor product of one matrix for every position. -/
def tensor (f : κ → Block C) : Matrix (κ → Fin 2) (κ → Fin 2) C :=
  Matrix.of fun x y => ∏ i, f i (x i) (y i)

theorem tensor_mul (f g : κ → Block C) : tensor (f*g) = tensor f*tensor g := by
  ext x y
  simp only [tensor,Matrix.mul_apply,Matrix.of_apply,Pi.mul_apply,Finset.prod_univ_sum,
    Fintype.piFinset_univ,Finset.prod_mul_distrib]

theorem tensor_one : tensor (1 : κ → Block C) = 1 := by
  ext x y
  simp only [tensor,Matrix.of_apply,Pi.one_apply,Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- One matrix at the position i. -/
def site (i : κ) (a : Block C) : Matrix (κ → Fin 2) (κ → Fin 2) C := tensor (Pi.mulSingle i a)

theorem site_mul (i : κ) (a b : Block C) : site i (a*b) = site i a*site i b := by
  rw [site,Pi.mulSingle_mul,tensor_mul]
  rfl

theorem site_one (i : κ) : site i (1 : Block C) = 1 := by rw [site,Pi.mulSingle_one,tensor_one]

theorem site_pow (i : κ) (a : Block C) (n : ℕ) : site i (a^n) = site i a^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,site_one]
  | succ n ih => rw [pow_succ,pow_succ,site_mul,ih]

theorem site_commute {i j : κ} (h : i ≠ j) (a b : Block C) : Commute (site i a) (site j b) := by
  have hc := (Pi.mulSingle_commute (f:=fun _ : κ => Block C) h a b).eq
  change _*_ = _*_
  rw [site,site,← tensor_mul,hc,tensor_mul]

theorem site_apply (i : κ) (a : Block C) (x y : κ → Fin 2) :
    site i a x y = a (x i) (y i) * ∏ j ∈ univ.erase i, (1 : Block C) (x j) (y j) := by
  rw [site,tensor,Matrix.of_apply,← Finset.mul_prod_erase _ _ (mem_univ i),Pi.mulSingle_eq_same]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj)]

theorem site_add (i : κ) (a b : Block C) : site i (a+b) = site i a+site i b := by
  ext x y
  simp only [site_apply,Matrix.add_apply,add_mul]

theorem site_smul (i : κ) (c : C) (a : Block C) : site i (c•a) = c•site i a := by
  ext x y
  simp only [site_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

/-- The sum of one matrix over all positions. -/
def whole (κ : Type*) [Fintype κ] [DecidableEq κ] (a : Block C) : Matrix (κ → Fin 2) (κ → Fin 2) C :=
  ∑ i, site i a

variable [Algebra ℂ C]

/-- An operator that commutes with all total powers commutes with the tensor power. -/
theorem commute_power (a : Block C) {Y : Matrix (κ → Fin 2) (κ → Fin 2) C}
    (h : ∀ n : ℕ, Commute Y (whole κ (a^n))) : Commute Y (tensor fun _ => a) := by
  let s : Set (Matrix (κ → Fin 2) (κ → Fin 2) C) := Set.range fun i => site i a
  have hs : s.Pairwise Commute := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    exact site_commute (fun h => hij (by rw [h])) a a
  haveI : IsMulCommutative (Algebra.adjoin ℂ s) := Algebra.isMulCommutative_adjoin ℂ hs
  let g (i : κ) : Algebra.adjoin ℂ s := ⟨site i a,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  let f : MvPolynomial κ ℂ →ₐ[ℂ] Algebra.adjoin ℂ s := MvPolynomial.aeval g
  let v : Algebra.adjoin ℂ s →ₐ[ℂ] Matrix (κ → Fin 2) (κ → Fin 2) C := (Algebra.adjoin ℂ s).val
  have hp (n : ℕ) : v (f (MvPolynomial.psum κ ℂ n)) = whole κ (a^n) := by
    simp only [MvPolynomial.psum,map_sum,map_pow,f,MvPolynomial.aeval_X,whole,site_pow]
    rfl
  have he (n : ℕ) : Commute Y (v (f (MvPolynomial.esymm κ ℂ n))) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [MvPolynomial.esymm_zero,map_one,map_one]
        exact Commute.one_right _
      have hq := congrArg (fun p => v (f p)) (MvPolynomial.mul_esymm_eq_sum κ ℂ n)
      simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum] at hq
      have hc : Commute Y ((n:Matrix (κ → Fin 2) (κ → Fin 2) C)*v (f (MvPolynomial.esymm κ ℂ n))) := by
        rw [hq]
        refine ((Commute.one_right Y).neg_right.pow_right _).mul_right
          (Commute.sum_right _ _ _ fun x hx => ?_)
        rw [hp]
        exact ((((Commute.one_right Y).neg_right.pow_right _).mul_right
          (ih _ (mem_filter.mp hx).2)).mul_right (h _))
      have hu : IsUnit ((n:ℂ)) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne')
      have hcast : (n:Matrix (κ → Fin 2) (κ → Fin 2) C) = algebraMap ℂ _ (n:ℂ) := (map_natCast _ n).symm
      rw [hcast,← Algebra.smul_def] at hc
      have := hc.smul_right ((n:ℂ)⁻¹)
      rwa [smul_smul,inv_mul_cancel₀ hu.ne_zero,one_smul] at this
  have ht (t : Finset κ) : v (∏ i ∈ t, g i) = tensor (fun i => if i ∈ t then a else 1) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,map_one]
      simp only [Finset.notMem_empty,ite_false]
      exact tensor_one.symm
    | insert i t hi ih =>
      rw [Finset.prod_insert hi,map_mul,ih]
      change site i a*_ = _
      rw [site,← tensor_mul]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj]
  have hf : v (f (MvPolynomial.esymm κ ℂ (Fintype.card κ))) = tensor fun _ => a := by
    rw [MvPolynomial.esymm,← Finset.card_univ,Finset.powersetCard_self,Finset.sum_singleton,map_prod]
    simp only [f,MvPolynomial.aeval_X]
    rw [ht]
    simp
  rw [← hf]
  exact he _

end Kpz.Yangian.Corrected.Spin
