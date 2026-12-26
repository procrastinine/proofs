import Kpz.YangianCorrected.SpinNatural
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The rotation of a physical window

A window is covered by finitely many maps from products of doublets that
commute with the spin. Through these maps a two by two matrix of determinant
one acts on the window. The action does not depend on the choice of the maps,
it commutes with every map between windows that commutes with the spin, and
on two adjacent windows it is the product of the two actions.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix Finset
open scoped Kronecker
namespace Kpz.Yangian.Corrected.Spin
open Fundamental Axis

variable {C : Type*} [CommRing C] [Algebra ℂ C]
variable {ω ω' : Type} [Fintype ω] [DecidableEq ω] [Fintype ω'] [DecidableEq ω']
variable {S : Triple (Matrix ω ω ℂ)} {S' : Triple (Matrix ω' ω' ℂ)}

theorem respects_of_spin {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {Y : Matrix (ν → Fin 2) (κ → Fin 2) ℂ} (h : ∀ i, whole ν (T i)*Y = Y*whole κ (T i)) :
    Respects Y := by
  intro x hx
  have he : x = x 0 1 • T e+x 1 0 • T f+x 0 0 • T Axis.h := by
    have h₁ : x 1 1 = -x 0 0 := by
      have : x 0 0+x 1 1 = 0 := hx
      linear_combination this
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T,h₁]
  rw [he]
  simp only [whole_add,whole_smul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,h]

/-- A map from a product of doublets to a window, and one in the opposite direction. -/
structure Chart (S : Triple (Matrix ω ω ℂ)) where
  κ : Type
  [fin : Fintype κ]
  [deq : DecidableEq κ]
  q : Matrix ω (κ → Fin 2) ℂ
  p : Matrix (κ → Fin 2) ω ℂ
  source : ∀ i, S i*q = q*whole κ (T i)
  target : ∀ i, whole κ (T i)*p = p*S i

attribute [instance] Chart.fin Chart.deq

structure Atlas (S : Triple (Matrix ω ω ℂ)) where
  E : Type
  [fin : Fintype E]
  chart : E → Chart S
  covers : ∑ e, (chart e).q*(chart e).p = 1

attribute [instance] Atlas.fin

/-- The action of a two by two matrix on a window. -/
def Atlas.action (A : Atlas S) (a : Block C) : Matrix ω ω C :=
  ∑ e, extend C (A.chart e).q*tensor (fun _ => a)*extend C (A.chart e).p

theorem extend_sum {m n E : Type*} (s : Finset E) (f : E → Matrix m n ℂ) :
    extend C (∑ e ∈ s, f e) = ∑ e ∈ s, extend C (f e) := by
  ext i j
  simp only [Matrix.map_apply,Matrix.sum_apply,map_sum]

variable {a : Block C}

/-- The action is compatible with every equivariant map. -/
theorem Atlas.natural (A : Atlas S) (A' : Atlas S') (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1)
    {T' : Matrix ω' ω ℂ} (h : ∀ i, S' i*T' = T'*S i) :
    extend C T'*A.action a = A'.action a*extend C T' := by
  have hc (e : A.E) (e' : A'.E) :
      tensor (fun _ => a)*extend C ((A'.chart e').p*T'*(A.chart e).q) =
        extend C ((A'.chart e').p*T'*(A.chart e).q)*tensor fun _ => a := by
    refine Respects.natural (respects_of_spin fun i => ?_) ha
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(A'.chart e').target,Matrix.mul_assoc _ (S' i),h,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ (S i),(A.chart e).source,← Matrix.mul_assoc]
  have h₁ : extend C T'*A.action a = ∑ e', ∑ e, extend C (A'.chart e').q*
      (extend C ((A'.chart e').p*T'*(A.chart e).q)*tensor fun _ => a)*extend C (A.chart e).p := by
    calc _ = extend C ((∑ e', (A'.chart e').q*(A'.chart e').p)*T')*A.action a := by
          rw [A'.covers,Matrix.one_mul]
      _ = _ := by
          rw [Matrix.sum_mul,extend_sum,Matrix.sum_mul]
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [Atlas.action,Matrix.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [extend_mul,Matrix.mul_assoc]
  have h₂ : A'.action a*extend C T' = ∑ e', ∑ e, extend C (A'.chart e').q*
      (tensor (fun _ => a)*extend C ((A'.chart e').p*T'*(A.chart e).q))*extend C (A.chart e).p := by
    calc _ = A'.action a*extend C (T'*∑ e, (A.chart e).q*(A.chart e).p) := by
          rw [A.covers,Matrix.mul_one]
      _ = _ := by
          rw [Matrix.mul_sum,extend_sum,Atlas.action,Matrix.sum_mul]
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [extend_mul,Matrix.mul_assoc]
  rw [h₁,h₂]
  simp only [hc]

theorem Atlas.unique (A A' : Atlas S) (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1) :
    A.action a = A'.action a := by
  have h := A.natural A' ha (T':=1) (fun i => by rw [Matrix.mul_one,Matrix.one_mul])
  rwa [extend_one,Matrix.one_mul,Matrix.mul_one] at h

/-- A matrix is the action if it is so on every chart. -/
theorem Atlas.action_of_fits (A : Atlas S) {M : Matrix ω ω C}
    (h : ∀ e, M*extend C (A.chart e).q = extend C (A.chart e).q*tensor fun _ => a) :
    M = A.action a := by
  calc M = M*extend C (∑ e, (A.chart e).q*(A.chart e).p) := by rw [A.covers,extend_one,Matrix.mul_one]
    _ = _ := by
      rw [extend_sum,Matrix.mul_sum,Atlas.action]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [extend_mul,← Matrix.mul_assoc,h]

/-- The total spin on two windows. -/
def pairSpin (S : Triple (Matrix ω ω ℂ)) (S' : Triple (Matrix ω' ω' ℂ)) :
    Triple (Matrix (ω × ω') (ω × ω') ℂ) := fun i => S i ⊗ₖ 1+1 ⊗ₖ S' i

/-- Splitting the positions of a joint product. -/
abbrev split (κ ν : Type) : (κ ⊕ ν → Fin 2) ≃ (κ → Fin 2) × (ν → Fin 2) :=
  Equiv.sumArrowEquivProdArrow κ ν (Fin 2)

section
variable {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

theorem whole_split (x : Block C) : whole (κ ⊕ ν) x =
    (whole κ x ⊗ₖ 1+1 ⊗ₖ whole ν x).submatrix (split κ ν) (split κ ν) := whole_both x

theorem tensor_split (a : Block C) : tensor (fun _ : κ ⊕ ν => a) =
    (tensor (fun _ : κ => a) ⊗ₖ tensor fun _ : ν => a).submatrix (split κ ν) (split κ ν) :=
  tensor_both _

theorem rows_split {m n l : Type} (X : Matrix m ((κ → Fin 2) × (ν → Fin 2)) C)
    (Y : Matrix ((κ → Fin 2) × (ν → Fin 2)) l C) (e : n → l) :
    X.submatrix id (split κ ν)*Y.submatrix (split κ ν) e = (X*Y).submatrix id e :=
  Matrix.submatrix_mul_equiv X Y id (split κ ν) e

theorem columns_split {m n l : Type} [Fintype l] (X : Matrix m l C) (Y : Matrix l n C)
    {m' n' : Type} (e : m' → m) (f : n' → n) :
    X.submatrix e id*Y.submatrix id f = (X*Y).submatrix e f :=
  (Matrix.submatrix_mul X Y e id f Function.bijective_id).symm
theorem pair_cover {m n : Type} {m' n' : Type} (q : Matrix m (κ → Fin 2) C) (p : Matrix (κ → Fin 2) n C)
    (q' : Matrix m' (ν → Fin 2) C) (p' : Matrix (ν → Fin 2) n' C) :
    (q ⊗ₖ q').submatrix id (split κ ν)*(p ⊗ₖ p').submatrix (split κ ν) id = (q*p) ⊗ₖ (q'*p') := by
  rw [rows_split,Matrix.submatrix_id_id,Matrix.mul_kronecker_mul]

theorem pair_term {m n : Type} {m' n' : Type} (a : Block C) (q : Matrix m (κ → Fin 2) C)
    (p : Matrix (κ → Fin 2) n C) (q' : Matrix m' (ν → Fin 2) C) (p' : Matrix (ν → Fin 2) n' C) :
    (q ⊗ₖ q').submatrix id (split κ ν)*tensor (fun _ => a)*(p ⊗ₖ p').submatrix (split κ ν) id =
      (q*tensor (fun _ => a)*p) ⊗ₖ (q'*tensor (fun _ => a)*p') := by
  rw [tensor_split,rows_split,rows_split,Matrix.submatrix_id_id,Matrix.mul_kronecker_mul,
    Matrix.mul_kronecker_mul]
end

theorem sum_kronecker {m n m' n' E E' : Type} [Fintype E] [Fintype E'] (f : E → Matrix m n C)
    (g : E' → Matrix m' n' C) : ∑ e : E × E', f e.1 ⊗ₖ g e.2 = (∑ e, f e) ⊗ₖ ∑ e, g e := by
  ext x y
  rw [Fintype.sum_prod_type]
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply]
  exact (Finset.sum_mul_sum univ univ (fun c => f c x.1 y.1) fun c => g c x.2 y.2).symm

def Chart.pair (c : Chart S) (c' : Chart S') : Chart (pairSpin S S') where
  κ := c.κ ⊕ c'.κ
  q := (c.q ⊗ₖ c'.q).submatrix id (split c.κ c'.κ)
  p := (c.p ⊗ₖ c'.p).submatrix (split c.κ c'.κ) id
  source i := by
    rw [whole_split,rows_split,← Matrix.submatrix_id_id (pairSpin S S' i),columns_split]
    congr 1
    rw [pairSpin,Matrix.add_mul,Matrix.mul_add]
    simp only [← Matrix.mul_kronecker_mul,c.source,c'.source,Matrix.one_mul,Matrix.mul_one]
  target i := by
    rw [whole_split,Matrix.submatrix_mul_equiv,← Matrix.submatrix_id_id (pairSpin S S' i),
      columns_split]
    congr 1
    rw [pairSpin,Matrix.add_mul,Matrix.mul_add]
    simp only [← Matrix.mul_kronecker_mul,c.target,c'.target,Matrix.one_mul,Matrix.mul_one]

def Atlas.pair (A : Atlas S) (A' : Atlas S') : Atlas (pairSpin S S') where
  E := A.E × A'.E
  chart e := (A.chart e.1).pair (A'.chart e.2)
  covers := by
    have h (e : A.E × A'.E) : ((A.chart e.1).pair (A'.chart e.2)).q*
        ((A.chart e.1).pair (A'.chart e.2)).p =
        ((A.chart e.1).q*(A.chart e.1).p) ⊗ₖ ((A'.chart e.2).q*(A'.chart e.2).p) :=
      pair_cover _ _ _ _
    rw [Finset.sum_congr rfl fun e _ => h e]
    refine (sum_kronecker (fun e => (A.chart e).q*(A.chart e).p)
      fun e => (A'.chart e).q*(A'.chart e).p).trans ?_
    rw [A.covers,A'.covers,Matrix.one_kronecker_one]

theorem extend_kronecker {m n m' n' : Type} (X : Matrix m n ℂ) (Y : Matrix m' n' ℂ) :
    extend C (X ⊗ₖ Y) = extend C X ⊗ₖ extend C Y := by
  ext x y
  simp only [Matrix.map_apply,Matrix.kroneckerMap_apply,map_mul]

theorem Atlas.pair_action (A : Atlas S) (A' : Atlas S') :
    (A.pair A').action a = A.action a ⊗ₖ A'.action a := by
  have h (e : A.E × A'.E) : extend C ((A.pair A').chart e).q*tensor (fun _ => a)*
      extend C ((A.pair A').chart e).p =
      (extend C (A.chart e.1).q*tensor (fun _ => a)*extend C (A.chart e.1).p) ⊗ₖ
        (extend C (A'.chart e.2).q*tensor (fun _ => a)*extend C (A'.chart e.2).p) := by
    have e₁ : extend C ((A.pair A').chart e).q =
        (extend C (A.chart e.1).q ⊗ₖ extend C (A'.chart e.2).q).submatrix id (split _ _) := by
      rw [← extend_kronecker]
      rfl
    have e₂ : extend C ((A.pair A').chart e).p =
        (extend C (A.chart e.1).p ⊗ₖ extend C (A'.chart e.2).p).submatrix (split _ _) id := by
      rw [← extend_kronecker]
      rfl
    rw [e₁,e₂]
    exact pair_term a _ _ _ _
  rw [Atlas.action,Atlas.action,Atlas.action,← sum_kronecker]
  exact Finset.sum_congr rfl fun e _ => h e

end Kpz.Yangian.Corrected.Spin
