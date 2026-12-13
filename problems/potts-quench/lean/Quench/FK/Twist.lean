module

public import Quench.FK.Transport

/-!
# Random clusters with a colour twist

A twisted cluster contributes the number of colours fixed by its holonomy.
A mark at one vertex is evaluated after transport from its own component
representative. All other components keep their unmarked multiplicities.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts

variable {V E G C : Type*} [Group G] [MulAction G C] [Fintype V] [DecidableEq V]
  [Fintype C]

namespace Walk

variable (ends : E → V × V) (g : E → G) (ω : Finset E)

def total (f : (V → C) → ℝ) := ∑ c, if compatible ends g ω c then f c else 0

def choices (C : Type*) [MulAction G C] [Fintype C] (k : Quotient (links ends ω)) :=
  ∑ a : C, if fixed ends g ω k a then (1 : ℝ) else 0

def partition (C : Type*) [MulAction G C] [Fintype C] :=
  ∏ k : Quotient (links ends ω), choices ends g ω C k

theorem total_eq (f : (V → C) → ℝ) :
    total ends g ω f =
      ∑ a : Quotient (links ends ω) → C,
        if ∀ k, fixed ends g ω k (a k) then f (extend ends g ω a) else 0 := by
  unfold total
  rw [← sum_filter, sum_subtype _ (p := compatible ends g ω) (fun _ => by simp) f,
    ← sum_filter, sum_subtype _ (p := fun a : Quotient (links ends ω) → C =>
      ∀ k, fixed ends g ω k (a k)) (fun _ => by simp) (fun a => f (extend ends g ω a))]
  exact (Fintype.sum_equiv (colouring C ends g ω).symm _ _ (fun _ => rfl)).symm

omit [DecidableEq V] in
theorem product_eq (f : Quotient (links ends ω) → C → ℝ) :
    (∑ a : Quotient (links ends ω) → C,
      if ∀ k, fixed ends g ω k (a k) then ∏ k, f k (a k) else 0) =
      ∏ k : Quotient (links ends ω), ∑ a : C, if fixed ends g ω k a then f k a else 0 := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  split
  · rename_i ha
    exact prod_congr rfl fun k _ => (ite_eq_left (ha k)).symm
  · rename_i ha
    push Not at ha
    obtain ⟨k, hk⟩ := ha
    exact (prod_eq_zero (mem_univ k) (ite_eq_right hk)).symm

theorem total_one (C : Type*) [MulAction G C] [Fintype C] :
    total ends g ω (fun _ : V → C => 1) = partition ends g ω C := by
  rw [total_eq, partition]
  simpa only [prod_const_one, choices] using product_eq ends g ω (fun _ (_ : C) => 1)

/-- The coefficient c is the mean after conditioning on the loop
constraints in the marked cluster. The identity also works if a
constraint rules out every colour. -/
theorem total_mark (x : V) (f : C → ℝ) (c : ℝ)
    (h : (∑ a : C, if fixed ends g ω (Quotient.mk (links ends ω) x) a
          then f (along ends g ω x • a) else 0) =
        c * choices ends g ω C (Quotient.mk (links ends ω) x)) :
    total ends g ω (fun b => f (b x)) = c * partition ends g ω C := by
  let i := Quotient.mk (links ends ω) x
  let F (k : Quotient (links ends ω)) (a : C) :=
    if k = i then f (along ends g ω x • a) else 1
  have hp (a : Quotient (links ends ω) → C) :
      (∏ k, F k (a k)) = f (extend ends g ω a x) := by
    rw [Fintype.prod_eq_single i fun k hk => ite_eq_right hk]
    exact ite_eq_left rfl
  have hc : (∏ k : Quotient (links ends ω), (if k = i then c else 1)) = c := by
    rw [Fintype.prod_eq_single i fun k hk => ite_eq_right hk, ite_eq_left rfl]
  have he := product_eq ends g ω F
  simp only [hp] at he
  rw [total_eq, he, partition, ← hc, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst k
    simpa [F, i] using h
  simp [F, hk, choices]

omit [Fintype V] [DecidableEq V] in
theorem choices_mem (C : Type*) [MulAction G C] [Fintype C]
    (k : Quotient (links ends ω)) : choices ends g ω C k ∈ Set.Icc (0:ℝ) (q C) := by
  refine ⟨sum_nonneg fun _ _ => by split <;> simp, ?_⟩
  simpa [q, choices] using sum_le_sum (s := univ) (fun a (_ : a ∈ (univ : Finset C)) =>
    show (if fixed ends g ω k a then (1 : ℝ) else 0) ≤ 1 by split <;> simp)

omit [DecidableEq V] in
theorem partition_le (C : Type*) [MulAction G C] [Fintype C] :
    partition ends g ω C ≤ q C ^ components (links ends ω) := by
  unfold partition
  rw [show components (links ends ω) = Fintype.card (Quotient (links ends ω)) from
    Nat.card_eq_fintype_card, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun k _ => (choices_mem ends g ω C k).1)
    fun k _ => (choices_mem ends g ω C k).2

end Walk

namespace Model

variable [DecidableEq C] (P : Model V E) (g : E → G) (T : Finset E)

def twistWeight (c : V → C) :=
  ∏ e ∈ T, (1 + P.odds e * δ (c (P.ends e).1) (g e • c (P.ends e).2))

def twistTotal (f : (V → C) → ℝ) := ∑ c, P.twistWeight g T c * f c

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem twist_expand (c : V → C) :
    P.twistWeight g T c =
      ∑ ω ∈ T.powerset, if Walk.compatible P.ends g ω c then P.openProd ω else 0 := by
  unfold twistWeight
  rw [prod_one_add]
  refine sum_congr rfl fun ω _ => ?_
  rw [prod_mul_distrib]
  split
  · rename_i h
    rw [prod_eq_one (f := fun e => δ (c (P.ends e).1) (g e • c (P.ends e).2))
      (fun e he => by simp [δ, h e he]), mul_one]
    rfl
  · rename_i h
    unfold Walk.compatible at h
    push Not at h
    obtain ⟨e, he, h⟩ := h
    exact mul_eq_zero_of_right _ (prod_eq_zero he (by simp [δ, h]))

theorem twist_total (f : (V → C) → ℝ) :
    P.twistTotal g T f = ∑ ω ∈ T.powerset, P.openProd ω * Walk.total P.ends g ω f := by
  unfold twistTotal
  simp only [twist_expand, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [Walk.total, mul_sum]
  exact sum_congr rfl fun c _ => by simp [ite_mul, mul_ite]

/-- Twisting by arbitrary permutations does not increase the partition
function of a ferromagnet. -/
theorem twist_le (hq : P.q = Potts.q C) :
    P.twistTotal g T (fun _ : V → C => 1) ≤ P.Z ⊥ T := by
  rw [twist_total, Z_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [Walk.total_one, weight, bot_sup_eq, hq]
  exact mul_le_mul_of_nonneg_left (Walk.partition_le _ _ _ C)
    (prod_nonneg fun e _ => P.nonneg e)

end Model

end Quench.FK
