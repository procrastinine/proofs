import Gacs.MarginalEntropy
import Gacs.PositiveUpdate

/-!
# Finite positive-rate cellular automata with entropy factorization

A uniform one-site lower bound fixes a contraction independent of the
number of sites. We allow different rules at each output with the same
wiring bound. No stationarity is needed for the one-step comparison.
-/

noncomputable section
open Finset
namespace Gacs.Erasure.Incidence

variable {I D A : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A]

def evolve (P : (I → A) → I → A → ℝ) (p : (I → A) → ℝ) :=
  mix p (parallel P)

structure Positive (σ : D → Equiv.Perm I) (P : (I → A) → I → A → ℝ) (ε : ℝ) : Prop where
  normalized : ∀ x, Stochastic (P x)
  reads : ∀ x y i, (∀ d, x (σ d i) = y (σ d i)) → P x i = P y i
  lower : ∀ x i a, ε ≤ P x i a

variable {σ : D → Equiv.Perm I} {P : (I → A) → I → A → ℝ} {ε r : ℝ}

omit [DecidableEq I] [DecidableEq D] [Fintype I] in
theorem Positive.split (H : Positive σ P ε) (z : A) (hr' : r < 1)
    (h : (Fintype.card D : ℝ)*r ≤ ε) :
    Local σ P (fun _ a => if a = z then 1 else 0) r := by
  refine ⟨H.normalized,⟨?_,?_⟩,H.reads,?_⟩
  · intro i a
    split <;> norm_num
  · intro i
    simp
  · intro x i a
    by_cases he : a = z
    · rw [ite_eq_left he,mul_one]
      have hl := one_add_mul_le_pow (show -2 ≤ -r by linarith) (Fintype.card D)
      rw [← sub_eq_add_neg] at hl
      unfold silent
      linarith [H.lower x i a]
    · rw [ite_eq_right he,mul_zero]
      exact (H.normalized x).nonneg i a

omit [Fintype D] [DecidableEq D] [DecidableEq A] in
theorem Positive.parallel (H : Positive σ P ε) :
    Stochastic (Incidence.parallel P) := by
  constructor
  · exact fun x z => prod_nonneg fun i _ => (H.normalized x).nonneg i (z i)
  · intro x
    unfold Incidence.parallel
    rw [← Fintype.prod_sum (P x)]
    exact prod_eq_one fun i _ => (H.normalized x).total i

omit [Fintype D] [DecidableEq D] [DecidableEq A] in
theorem Positive.mass (H : Positive σ P ε) (p : (I → A) → ℝ) :
    ∑ x, evolve P p x = ∑ x, p x := by
  unfold evolve mix
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [← mul_sum,H.parallel.total,mul_one]

theorem Positive.decay [Nonempty I] (H : Positive σ P ε)
    (hr : 0 ≤ r) (hr' : r < 1) (hε : (Fintype.card D : ℝ)*r ≤ ε)
    {p q : (I → A) → ℝ} (h : Valid p q)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    {z : A} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tensorizes q z a)
    (fix : evolve P q = q) (n : ℕ) :
    kl ((evolve P)^[n] p) q ≤ (1-a*r^Fintype.card D)^n * kl p q := by
  have ht (t : ℕ) : Valid ((evolve P)^[t] p) q ∧ ∑ x, (evolve P)^[t] p x = 1 := by
    induction t with
    | zero => exact ⟨h,hp⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have v : Valid (evolve P ((evolve P)^[t] p)) (evolve P q) := H.parallel.valid ih.1
      rw [fix] at v
      exact ⟨v, (H.mass _).trans ih.2⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    have hv := ht n
    have hc : kl (evolve P ((evolve P)^[n] p)) (evolve P q) ≤
        (1-a*r^Fintype.card D)*kl ((evolve P)^[n] p) q :=
      contract (H.split z hr' hε) hr hr' hv.1 hv.2 hq z ha ha' (T.factors hv.1 hv.2)
    rw [fix] at hc
    refine hc.trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ?_))
    exact (mul_le_mul_of_nonneg_right ha' (pow_nonneg hr _)).trans (by
      rw [one_mul]; exact pow_le_one₀ hr hr'.le)

/-- A choice of coin depending only on the degree and the positivity bound. -/
theorem coin_exists (d : ℕ) (h : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (d : ℝ)*r ≤ ε := by
  let r : ℝ := min (1/2) (ε / (d+1 : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hb : r*(d+1 : ℝ) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨r,hr,lt_of_le_of_lt (min_le_left _ _) (by norm_num),by nlinarith⟩

end Gacs.Erasure.Incidence
