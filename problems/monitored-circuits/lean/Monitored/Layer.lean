module

public import Monitored.Budget
public import Mathlib.Data.Finset.Prod

/-!
# A row as a signed sum of operators

The untouched row and every ordered pair can all be evaluated
under the same law of independent bonds. In a pair term, both
the coefficient and the mixed difference ignore the values of
the two selected bonds.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored.Row

variable {E : Type*} [DecidableEq E] {s : Finset E} {n : ℕ} {p : ℝ}

abbrev Pick (E : Type*) := Option (E × E)
abbrev Config (E : Type*) := List (Finset E)
abbrev Pattern (E : Type*) := List (Pick E)

def picks (s : Finset E) : Finset (Pick E) := insert none (s.offDiag.image some)

@[simp] theorem none_mem (s : Finset E) : none ∈ picks s := mem_insert_self _ _

@[simp] theorem pair_mem (i j : E) :
    some (i,j) ∈ picks s ↔ i ∈ s ∧ j ∈ s ∧ i ≠ j := by simp [picks, mem_offDiag]

theorem sum_picks (s : Finset E) (f : Pick E → ℝ) :
    ∑ z ∈ picks s, f z = f none + ∑ i ∈ s, ∑ j ∈ s.erase i, f (some (i,j)) := by
  rw [picks, sum_insert (by simp), sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have he : s.offDiag = (s ×ˢ s).filter fun t => t.1 ≠ t.2 := by ext; simp [and_assoc]
  rw [he, sum_filter, sum_product]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hh : s.erase i = s.filter (fun j => i ≠ j) := by
    ext
    simp [and_comm, ne_comm]
  rw [hh, sum_filter]

theorem independent_erase (p : ℝ) {e : E} (he : e ∈ s) (f : Finset E → ℝ) :
    independent s p (fun t => f (t.erase e)) = independent (s.erase e) p f := by
  have h : ∀ t ∈ (s.erase e).powerset, e ∉ t :=
    fun _ ht h => notMem_erase _ _ (mem_powerset.mp ht h)
  have h₁ : independent (s.erase e) p (fun t => f (t.erase e)) = independent (s.erase e) p f := by
    refine sum_congr rfl fun t ht => ?_
    simp only [erase_eq_of_notMem (h t ht)]
  have h₂ : independent (s.erase e) p (addOne e (fun t => f (t.erase e))) =
      independent (s.erase e) p f := by
    refine sum_congr rfl fun t ht => ?_
    rw [addOne, erase_insert (h t ht)]
  have ha := independent_add (s.erase e) e (notMem_erase _ _) p (fun t => f (t.erase e))
  rw [insert_erase he, h₁, h₂] at ha
  rw [ha]
  ring

omit [DecidableEq E] in
theorem independent_sum {I : Type*} (s : Finset E) (p : ℝ) (S : Finset I)
    (f : I → Finset E → ℝ) :
    independent s p (fun t => ∑ j ∈ S, f j t) = ∑ j ∈ S, independent s p (f j) := by
  simp only [independent, mul_sum]
  exact sum_comm

omit [DecidableEq E] in
theorem independent_bound (s : Finset E) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : Finset E → ℝ} (h : ∀ t ∈ s.powerset, |f t| ≤ g t) :
    |independent s p f| ≤ independent s p g := by
  unfold independent
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun t ht => ?_
  have hw : 0 ≤ p^t.card * (1-p)^(s.card-t.card) :=
    mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hp') _)
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h t ht) hw

def test : Pick E → Finset E → (Finset E → ℝ) → ℝ
  | none, t, f => f t
  | some (i,j), t, f => change j (change i f) ((t.erase i).erase j)

structure Layer (s : Finset E) where
  p : ℝ
  nonneg : 0 ≤ p
  le_one : p ≤ 1
  d : ℕ → ℝ
  bound : ∀ j, j+2 ≤ s.card → 0 ≤ d j ∧ d j ≤ p*(1-p)/s.card

namespace Layer

variable (a : Layer s)

def coeff : Pick E → Finset E → ℝ
  | none, _ => 1
  | some (i,j), t => -a.d ((t.erase i).erase j).card

def actual (f : Finset E → ℝ) := independent s a.p f - correction s a.p a.d f

theorem expansion (f : Finset E → ℝ) :
    a.actual f = ∑ c ∈ picks s, independent s a.p (fun t => a.coeff c t * test c t f) := by
  rw [sum_picks, actual, correction, sub_eq_add_neg, ← sum_neg_distrib]
  simp only [test, coeff, one_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  let ht (u : Finset E) : ℝ := -a.d u.card * change j (change i f) u
  rw [independent_erase a.p hi (fun t => ht (t.erase j)), independent_erase a.p hj ht]
  simp [independent, ht, ← sum_neg_distrib]

theorem coeff_bound (c : Pick E) (hc : c ∈ picks s) (t : Finset E) (ht : t ∈ s.powerset) :
    |a.coeff c t| ≤ if c = none then 1 else 1 / (4 * s.card : ℝ) := by
  rcases c with _ | ⟨i,j⟩
  · simp [coeff]
  obtain ⟨hi,hj,hn⟩ := (pair_mem i j).mp hc
  have hk := card_le_card (erase_subset_erase j (erase_subset_erase i (mem_powerset.mp ht)))
  have hj' := mem_erase.mpr ⟨hn.symm,hj⟩
  have hn' := card_pos.mpr ⟨j,hj'⟩
  rw [card_erase_of_mem hj', card_erase_of_mem hi] at hk
  rw [card_erase_of_mem hi] at hn'
  have h := a.bound ((t.erase i).erase j).card (by omega)
  have hs : 0 < (s.card:ℝ) := by exact_mod_cast (by omega : 0 < s.card)
  simp only [coeff, abs_neg, abs_of_nonneg h.1, reduceCtorEq, ↓reduceIte]
  refine h.2.trans ?_
  rw [div_le_div_iff₀ hs (by positivity)]
  nlinarith only [mul_nonneg hs.le (sq_nonneg (2*a.p-1))]

theorem exact_measurement (hs : s.card = n+2) {m : ℕ} (hm : m ≤ n+2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hmean : (m:ℝ) = (n+2:ℝ)*p) :
    ∃ a : Layer s, a.p = p ∧ ∀ f, a.actual f = level s f m := by
  obtain ⟨d,hd,he⟩ := measurement_budget hs hm hp hp' hmean
  have hb (j : ℕ) (hj : j+2 ≤ s.card) : 0 ≤ d j ∧ d j ≤ p*(1-p)/s.card := by
    rw [hs]; push_cast
    exact hd j (by omega)
  refine ⟨⟨p,hp,hp',d,hb⟩,rfl,fun f => ?_⟩
  change independent s p f - correction s p d f = _
  linarith [he f]

theorem exact_gates (hs : s.card = n+2) (L : List ℝ)
    (hb : ∀ b ∈ L, 0 ≤ b ∧ (n+2:ℝ)*b ≤ 1) :
    ∃ a : Layer s, a.p = density L ∧ ∀ f, a.actual f = drawings s L f := by
  obtain ⟨d,hd,he⟩ := gate_budget hs L hb
  have hc := concentrated_occupied (n := n+1) L (by
    push_cast; rw [show (n:ℝ)+1+1 = n+2 by ring]; exact hb)
  have hd' (j : ℕ) (hj : j+2 ≤ s.card) : 0 ≤ d j ∧ d j ≤ density L*(1-density L)/s.card := by
    rw [hs]; push_cast
    exact hd j (by omega)
  refine ⟨⟨density L,hc.nonneg,hc.le_one,d,hd'⟩,rfl,fun f => ?_⟩
  change independent s (density L) f - correction s (density L) d f = _
  linarith [he f]

end Layer
end Monitored.Row
