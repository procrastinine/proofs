import Gacs.FaultBudget

/-!
# Products of optimum nonnegative readouts

Arbitrary correlations between the systems are allowed. The only joint
tests used are products of one test per system, including the mass test.
A product of optimizing laws attains the bound.
-/

open Finset
noncomputable section
namespace Gacs.Fault

variable {I Ω : Type*} [Fintype I] [DecidableEq I] {X A : I → Type*}

def tensor (f : ∀ i, X i → ℝ) (x : ∀ i, X i) := ∏ i, f i (x i)

omit [DecidableEq I] in
theorem tensor_nonneg {f : ∀ i, X i → ℝ} (hf : ∀ i x, 0 ≤ f i x) (x : ∀ i, X i) :
    0 ≤ tensor f x := prod_nonneg fun i _ => hf i (x i)

def joint (C : ∀ i, Tests (X i) (A i)) : Tests (∀ i, X i) (∀ i, A i) where
  pay := fun a => tensor fun i => (C i).pay (a i)
  bound := fun a => ∏ i, (C i).bound (a i)
  nn := fun a => tensor_nonneg fun i x => (C i).nn (a i) x
  bn := fun a => prod_nonneg fun i _ => (C i).bn (a i)
  unit := fun i => (C i).unit
  pay_unit := by simp [tensor,Tests.pay_unit]
  bound_unit := by simp [Tests.bound_unit]
  ideal := fun i => (C i).ideal
  silent := by
    intro a
    by_cases h : ∃ i, (C i).pay (a i) (C i).ideal = 0
    · obtain ⟨i,h⟩ := h
      exact Or.inl (prod_eq_zero (mem_univ i) h)
    · push Not at h
      have ht i := ((C i).silent (a i)).resolve_left (h i)
      right
      simp [tensor,fun i => (ht i).1,fun i => (ht i).2]

variable [∀ i, Fintype (X i)] {C : ∀ i, Tests (X i) (A i)}

theorem partial_product [Fintype Ω] {p : Ω → ℝ} {x : Ω → ∀ i, X i} {b : ℝ}
    (hp : ∀ w, 0 ≤ p w)
    (hc : ∀ a, avg p ((joint C).pay a ∘ x) ≤ b * (joint C).bound a)
    {f : ∀ i, X i → ℝ} (hf : ∀ i y, 0 ≤ f i y) (s : Finset I) (a : ∀ i, A i) :
    avg p (fun w => (∏ i ∈ s, f i (x w i)) *
        ∏ i ∈ sᶜ, (C i).pay (a i) (x w i)) ≤
      b * (∏ i ∈ s, (C i).value (f i)) * ∏ i ∈ sᶜ, (C i).bound (a i) := by
  induction s using Finset.induction_on generalizing a with
  | empty => simpa [joint,tensor,Function.comp_def] using hc a
  | @insert j s hj ih =>
    let u := sᶜ.erase j
    let q := fun w => p w * (∏ i ∈ s, f i (x w i)) *
      ∏ i ∈ u, (C i).pay (a i) (x w i)
    let d := b * (∏ i ∈ s, (C i).value (f i)) * ∏ i ∈ u, (C i).bound (a i)
    have hq (w : Ω) : 0 ≤ q w := mul_nonneg
      (mul_nonneg (hp w) (prod_nonneg fun i _ => hf i _))
      (prod_nonneg fun i _ => (C i).nn _ _)
    have hd (r : A j) :
        avg q ((C j).pay r ∘ fun w => x w j) ≤ d * (C j).bound r := by
      have hh := ih (Function.update a j r)
      have hj' : j ∈ sᶜ := mem_compl.mpr hj
      have hv (g : ∀ i, A i → ℝ) :
          (∏ i ∈ sᶜ, g i (Function.update a j r i)) =
            (∏ i ∈ u, g i (a i)) * g j r := by
        rw [← prod_erase_mul _ _ hj', Function.update_self]
        congr 1
        exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
      have hw (w : Ω) := hv fun i z => (C i).pay z (x w i)
      have hb := hv fun i z => (C i).bound z
      simp only [hw,hb,avg,← mul_assoc] at hh
      simpa only [avg,Function.comp_def,q,d,← mul_assoc] using hh
    have ht := Tests.weighted_map hq hd (hf j)
    simp only [compl_insert, prod_insert hj]
    refine le_trans (le_of_eq ?_) (le_trans ht (le_of_eq ?_))
    · unfold avg
      apply sum_congr rfl
      intro w _
      simp only [q,u,Function.comp_apply]
      ring
    · unfold d u
      ring

theorem simultaneous [Fintype Ω] {p : Ω → ℝ} {x : Ω → ∀ i, X i} {b : ℝ}
    (hp : ∀ w, 0 ≤ p w)
    (hc : ∀ a, avg p ((joint C).pay a ∘ x) ≤ b * (joint C).bound a)
    {f : ∀ i, X i → ℝ} (hf : ∀ i y, 0 ≤ f i y) :
    avg p (tensor f ∘ x) ≤ b * ∏ i, (C i).value (f i) := by
  simpa [tensor,Function.comp_def] using
    partial_product hp hc hf univ (joint C).unit

theorem independent_avg (p f : ∀ i, X i → ℝ) :
    avg (tensor p) (tensor f) = ∏ i, avg (p i) (f i) := by
  simp only [tensor,avg,Fintype.prod_sum,prod_mul_distrib]

theorem independent {p : ∀ i, X i → ℝ} (hp : ∀ i, (C i).Admissible (p i)) :
    (joint C).Admissible (tensor p) := by
  refine ⟨tensor_nonneg fun i => (hp i).nn, ?_,fun a => ?_⟩
  · rw [show (∑ x, tensor p x) = ∏ i, ∑ y, p i y from (Fintype.prod_sum p).symm]
    simp [fun i => (hp i).total]
  · change avg (tensor p) (tensor fun i => (C i).pay (a i)) ≤ ∏ i, (C i).bound (a i)
    rw [independent_avg]
    exact prod_le_prod₀ (fun i _ => sum_nonneg fun y _ =>
      mul_nonneg ((hp i).nn y) ((C i).nn _ y)) (fun i _ => (hp i).bounds _)

/-- Exact product identity. No independence hypothesis is imposed on a maximizer. -/
theorem value_product (C : ∀ i, Tests (X i) (A i))
    {f : ∀ i, X i → ℝ} (hf : ∀ i y, 0 ≤ f i y) :
    (joint C).value (tensor f) = ∏ i, (C i).value (f i) := by
  apply le_antisymm
  · have hp := (joint C).opt_admissible (tensor f)
    have h := simultaneous (x := id) (C := C) (b := 1) hp.nn
      (fun a => by rw [one_mul]; exact hp.bounds a) hf
    simpa [Tests.value] using h
  · have hp := independent fun i => (C i).opt_admissible (f i)
    have h := hp.le (tensor f)
    rw [independent_avg] at h
    exact h

end Gacs.Fault
