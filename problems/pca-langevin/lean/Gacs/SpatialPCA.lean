import Gacs.ErasureBudget
import Gacs.FiniteMixing

/-!
# Spatial information required by positive-rate parallel storage

The input and its exterior are deterministic observations of a row.
Every incidence coin at an input in the block can succeed simultaneously.
The restriction on information is obtained without a factorization
assumption on any stationary law.
-/

noncomputable section
namespace Gacs.Erasure.Incidence

open Finset

variable {I D A H : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A] [Fintype H]

def erased (B : Finset I) (D : Type*) [Fintype D] [DecidableEq D] :=
  univ.filter fun c : I → D → Bool => ∀ i ∈ B, c i = fun _ => true

theorem erased_mass (B : Finset I) (r : ℝ) :
    ∑ c ∈ erased B D, law r c = (r^Fintype.card D)^B.card := by
  let test := fun (i : I) (v : D → Bool) => if i ∈ B → v = fun _ => true then row r v else 0
  have he (i : I) : ∑ v, test i v = if i ∈ B then r^Fintype.card D else 1 := by
    by_cases e : i ∈ B <;> simp [test,e,row_total,row_const,coin]
  rw [erased,sum_filter]
  calc
    _ = ∑ c : I → D → Bool, ∏ i, test i (c i) := by
      apply sum_congr rfl
      intro c _
      by_cases h : ∀ i ∈ B, c i = fun _ => true
      · rw [ite_eq_left h]
        refine prod_congr rfl fun i _ => ?_
        exact (ite_eq_left (h i)).symm
      · rw [ite_eq_right h]
        obtain ⟨i,hi⟩ := not_forall.mp h
        exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
    _ = _ := by
      rw [← Fintype.prod_sum test]
      simp_rw [he]
      simp [prod_ite_mem]

variable {σ : D → Equiv.Perm I} {P : (I → A) → I → A → ℝ}
  {p : H → (I → A) → ℝ} {w : H → ℝ} {ε r : ℝ}

theorem Local.loss {fresh : I → A → ℝ} (L : Local σ P fresh r) (hr : 0 ≤ r) (hr' : r < 1)
    (h : Ensemble w p)
    (z : A) (B : Finset I) :
    (r^Fintype.card D)^B.card *
        max (information w (observe p (mask z B)) -
          spatial (mix w p) (mask z B) (mask z Bᶜ)) 0 ≤
      information w p - information w (after p (Incidence.parallel P)) := by
  let K := conditional σ P fresh r
  have eq : branches (law r) K = Incidence.parallel P := by
    funext x y
    exact reconstruct σ P fresh hr' x y
  rw [← eq]
  refine spatial_spent h _ _ (law_nonneg hr hr'.le) (law_total r) (L.kernel hr')
    (erased B D) ?_ (erased_mass B r).symm.le (pow_nonneg (pow_nonneg hr _) _)
  intro c hc
  have hK : Stochastic (K c) := L.kernel hr' c
  refine ⟨K c,hK,?_⟩
  funext x
  apply L.ignores c
  intro i hi
  have he : i ∉ B := fun e => (mem_filter.mp hi).2 ((mem_filter.mp hc).2 i e)
  simp [mask,he]

theorem Positive.loss (H₀ : Positive σ P ε) (hr : 0 ≤ r) (hr' : r < 1)
    (hε : (Fintype.card D : ℝ)*r ≤ ε) (h : Ensemble w p)
    (z : A) (B : Finset I) :
    (r^Fintype.card D)^B.card *
        max (information w (observe p (mask z B)) -
          spatial (mix w p) (mask z B) (mask z Bᶜ)) 0 ≤
      information w p - information w (after p (Incidence.parallel P)) :=
  (H₀.split z hr' hε).loss hr hr' h z B

theorem Positive.storage (H₀ : Positive σ P ε) (hr : 0 ≤ r) (hr' : r < 1)
    (hε : (Fintype.card D : ℝ)*r ≤ ε) (z : A) (B : ℕ → Finset I) (T k : ℕ)
    (hk : ∀ t < T, (B t).card = k)
    (p : ℕ → H → (I → A) → ℝ) (h : Ensemble w (p 0))
    (update : ∀ t, p (t+1) = after (p t) (Incidence.parallel P)) :
    (r^Fintype.card D)^k * ∑ t ∈ range T,
      max (information w (observe (p t) (mask z (B t))) -
        spatial (mix w (p t)) (mask z (B t)) (mask z (B t)ᶜ)) 0 ≤ entropy w := by
  have ht (t : ℕ) : Ensemble w (p t) := by
    induction t with
    | zero => exact h
    | succ t ih =>
      rw [update]
      exact ⟨h.positive,h.mass,ih.prob.after H₀.parallel⟩
  refine budget w p (fun t => mask z (B t)) (fun t => mask z (B t)ᶜ)
    T (fun t _ => ht t) ?_
  intro t he
  rw [update,← hk t he]
  exact H₀.loss hr hr' hε (ht t) z _

end Gacs.Erasure.Incidence
