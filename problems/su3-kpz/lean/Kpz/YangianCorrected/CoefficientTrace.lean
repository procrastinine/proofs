import Kpz.YangianCorrected.CoefficientCompatibility
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

/-!
# Vanishing of the scalar defect

Contract the defect with the full spin. The twist is orthogonal to the
full spin, so the resulting equality involves two commutators. A trace
against the adjoint of the scalar defect annihilates both.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

open Coproduct
variable {q j : Triple A} {X Y Z W : Block A}

theorem coupling_twist (hq : Spin q) :
    coupling (total q) (twist T (lift q)) = 0 := by
  ext i k
  simp only [coupling,total,Pi.add_apply,lift,twist,two_mul,Matrix.mul_apply,
    Matrix.sub_apply,Matrix.add_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [T,scalar]
  · linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) -2 * hq.ef
  · linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) 2 * hq.hf
  · linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) -2 * hq.he
  · linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) 2 * hq.ef

theorem coupling_pair (hx : Invariant q X) (U V : Triple (Block A)) :
    coupling (total q) (applyPair U V X) =
      coupling (total q) U * X - X * coupling (total q) V := by
  simp only [coupling,applyPair]
  linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring))
    -2 * hx e * V f - 2 * hx f * V e - hx h * V h

theorem coupling_error (hq : Spin q) (hx : Invariant q X) (hy : Invariant q Y) (j : Triple A) :
    coupling (total q) (error q j X Y) =
      ⁅coupling (total q) T,X⁆ + ⁅coupling (total q) (lift j),Y⁆ := by
  have hadd (U V : Triple (Block A)) : coupling (total q) (U+V) =
      coupling (total q) U + coupling (total q) V := by
    simp only [coupling,Pi.add_apply]
    noncomm_ring
  have hsub (U V : Triple (Block A)) : coupling (total q) (U-V) =
      coupling (total q) U - coupling (total q) V := by
    simp only [coupling,Pi.sub_apply]
    noncomm_ring
  rw [error,solved,hadd,coupling_pair hx,coupling_pair hy,plus,minus,hadd,hsub,
    coupling_twist hq,add_zero,sub_zero,Ring.lie_def,Ring.lie_def]

theorem coupling_scale (q : Triple A) (d : A) :
    tr (coupling (total q) (scale d)) = 6*d := by
  simp only [tr,coupling,total,Pi.add_apply,scale,two_mul,Matrix.mul_apply,
    Matrix.add_apply,Fin.sum_univ_two]
  simp [T,lift,scalar]
  noncomm_ring

theorem tr_scalar_mul (d : A) (M : Block A) : tr (scalar d * M) = d * tr M := by
  rw [tr,tr,scalar_mul,scalar_mul,mul_add]

theorem coupling_comm {d : A} (hq : ∀ i, ⁅q i,d⁆ = 0)
    {U : Triple (Block A)} (hu : ∀ i, ⁅U i,scalar d⁆ = 0) :
    ⁅coupling (total q) U,scalar d⁆ = 0 := by
  simp only [coupling,two_mul,add_lie,prod_lie,hu,invariant_scalar hq _,
    zero_mul,mul_zero,add_zero]

theorem mul_commutator {X Y : Block A} {d : A} (h : ⁅X,scalar d⁆ = 0) :
    scalar d * ⁅X,Y⁆ = ⁅X,scalar d * Y⁆ := by rw [lie_prod,h,zero_mul,zero_add]

section Physical
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {S J : Triple (Matrix ι ι ℂ)} {U V W₁ W₂ : Block (Matrix ι ι ℂ)}

/-- The commutant of the physical action is closed under taking adjoints. -/
def Closed (S J : Triple (Matrix ι ι ℂ)) := ∀ d : (Matrix ι ι ℂ), (∀ i, ⁅S i,d⁆ = 0) → (∀ i, ⁅J i,d⁆ = 0) →
  (∀ i, ⁅S i,dᴴ⁆ = 0) ∧ (∀ i, ⁅J i,dᴴ⁆ = 0)

theorem closed_of_adjoint (se : (S e)ᴴ = S f) (sh : (S h)ᴴ = S h)
    (je : (J e)ᴴ = -J f) (jh : (J h)ᴴ = -J h) : Closed S J := by
  intro d hs hj
  have ht (X : (Matrix ι ι ℂ)) (hx : ⁅X,d⁆ = 0) : ⁅Xᴴ,dᴴ⁆ = 0 := by
    rw [Ring.lie_def,sub_eq_zero,← conjTranspose_mul,← conjTranspose_mul,
      (sub_eq_zero.mp hx : X*d=d*X)]
  have sf : (S f)ᴴ = S e := by rw [← se,conjTranspose_conjTranspose]
  have jf : (J f)ᴴ = -J e := by rw [← neg_eq_iff_eq_neg.mpr je,conjTranspose_neg,
    conjTranspose_conjTranspose]
  constructor
  · intro i
    cases i with
    | e => simpa only [sf] using ht _ (hs f)
    | f => simpa only [se] using ht _ (hs e)
    | h => simpa only [sh] using ht _ (hs h)
  · intro i
    cases i with
    | e => simpa only [jf,neg_lie,neg_eq_zero] using ht _ (hj f)
    | f => simpa only [je,neg_lie,neg_eq_zero] using ht _ (hj e)
    | h => simpa only [jh,neg_lie,neg_eq_zero] using ht _ (hj h)

theorem cyclic (X Y : Block (Matrix ι ι ℂ)) : trace (tr ⁅X,Y⁆) = 0 := by
  simp only [tr,Ring.lie_def,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,
    trace_add,trace_sub]
  rw [trace_mul_comm (X 0 0),trace_mul_comm (X 0 1),trace_mul_comm (X 1 0),
    trace_mul_comm (X 1 1)]
  abel

theorem scalar_vanish (hq : Spin S) (hc : Closed S J) (hu : Invariant S U)
    (hv : Invariant S V) {d : (Matrix ι ι ℂ)} (hs : ∀ i, ⁅S i,d⁆ = 0) (hj : ∀ i, ⁅J i,d⁆ = 0)
    (he : error S J U V = scale d) : d = 0 := by
  obtain ⟨hd,hj'⟩ := hc d hs hj
  have hh := coupling_error hq hu hv J
  rw [he] at hh
  have h₁ : ⁅coupling (total S) T,scalar dᴴ⁆ = 0 :=
    coupling_comm hd (fun i => separate (fun _ => dᴴ) i i)
  have h₂ : ⁅coupling (total S) (lift J),scalar dᴴ⁆ = 0 := by
    apply coupling_comm hd
    intro i
    rw [lift,scalar_lie,hj']
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have ht := congrArg (fun X => trace (tr (scalar dᴴ * X))) hh
  have ta (X Y : Block (Matrix ι ι ℂ)) : tr (X+Y) = tr X + tr Y := by
    simp only [tr,Matrix.add_apply]
    abel
  rw [tr_scalar_mul,coupling_scale,mul_add,mul_commutator h₁,mul_commutator h₂,
    ta,trace_add,cyclic,cyclic,zero_add] at ht
  have hm : dᴴ * (6 * d) = (6:ℂ) • (dᴴ*d) := by
    rw [← mul_smul_comm]
    congr 1
    rw [show (6:ℂ) = ((6:ℕ):ℂ) by norm_num,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
    norm_num
  rw [hm,trace_smul,smul_eq_mul,mul_eq_zero] at ht
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp (ht.resolve_left (by norm_num))

theorem solve_traceless (hq : Spin S) (hj : Covariant S J) (hc : Closed S J)
    (hs : residual S J = 0) (hy : Invariant S V) (hz : Invariant S W₁) (hw : Invariant S W₂)
    (hp : error S J V W₁ = 0) (hr : error S J W₁ W₂ = 0)
    (ht : ∀ i, tr (error S J 0 V i) = 0) :
    let X := correction (error S J 0 V)
    Invariant S X ∧ tr X = 0 ∧ error S J X V = 0 := by
  obtain ⟨hx,htr,d,hd,hj',he⟩ := prepare_coefficient hq hj hs hy hz hw hp hr ht
  have h0 := scalar_vanish hq hc hx hy hd hj' he
  refine ⟨hx,htr,he.trans ?_⟩
  subst d
  have hs : scalar (0:(Matrix ι ι ℂ)) = 0 := by ext a b; fin_cases a <;> fin_cases b <;> rfl
  funext i
  rw [scale,hs,zero_mul,Pi.zero_apply]

end Physical

end Fundamental
end Kpz.Yangian.Corrected

