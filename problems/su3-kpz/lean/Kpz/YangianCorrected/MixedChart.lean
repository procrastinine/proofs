import Kpz.YangianCorrected.SpinParity

/-!
# Charts of opposite parity

If the central sign varies between spin sectors, there are two
charts of opposite parity and a matrix unit that connects them.
-/

noncomputable section
open Matrix Finset
open scoped Kronecker
namespace Kpz.Yangian.Corrected.Spin
open Fundamental

variable {ω κ ν : Type} [Fintype ω] [DecidableEq ω] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  {C : Type*} [CommRing C] [Algebra ℂ C] {g : Block C}
  {S : Triple (Matrix ω ω ℂ)}

theorem Atlas.projects (A : Atlas S) (hg : g 0 0*g 1 1-g 0 1*g 1 0 = 1)
    {X : Matrix (κ → Fin 2) ω ℂ} (hx : ∀ i, whole κ (T i)*X = X*S i) :
    extend C X*A.action g = tensor (fun _ : κ => g)*extend C X := by
  have hc (e : A.E) : tensor (fun _ => g)*extend C (X*(A.chart e).q) =
      extend C (X*(A.chart e).q)*tensor fun _ => g := by
    refine Respects.natural (respects_of_spin fun i => ?_) hg
    rw [← Matrix.mul_assoc,hx,Matrix.mul_assoc,(A.chart e).source,Matrix.mul_assoc]
  rw [Atlas.action,Matrix.mul_sum]
  calc _ = ∑ e, tensor (fun _ : κ => g)*extend C X*extend C ((A.chart e).q*(A.chart e).p) := by
        refine sum_congr rfl fun e _ => ?_
        simp only [extend_mul] at hc ⊢
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hc]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_sum,← extend_sum,A.covers,extend_one,Matrix.mul_one]

theorem Atlas.mixed [Nonempty ω] (A : Atlas S) (hn : ¬ ∃ n, Pure S n) :
    ∃ e f : A.E, (A.chart e).p ≠ 0 ∧ (A.chart f).q ≠ 0 ∧
      ¬ (Even (Fintype.card (A.chart e).κ) ↔ Even (Fintype.card (A.chart f).κ)) := by
  have ha : ∃ e, (A.chart e).p ≠ 0 := by
    by_contra! h
    have hh := A.covers
    simp [h] at hh
  obtain ⟨e,he⟩ := ha
  by_contra! h
  refine hn ⟨Fintype.card (A.chart e).κ,A,?_⟩
  rw [Atlas.action,← A.covers,Finset.smul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [extend_self,extend_self,tensor_central,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  by_cases hf : (A.chart f).q = 0
  · simp [hf]
  · simp only [neg_one_pow_eq_ite,h e f he hf]

theorem chart_unit {B H : Chart S} (hp : B.p ≠ 0) (hq : H.q ≠ 0) :
    ∃ x y : ω, B.p*Matrix.single x y (1:ℂ)*H.q ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hi
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hq
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  refine ⟨x,y,fun h => mul_ne_zero hx hj ?_⟩
  simpa [Matrix.mul_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel] using congrArg (fun M => M i j) h

end Kpz.Yangian.Corrected.Spin
