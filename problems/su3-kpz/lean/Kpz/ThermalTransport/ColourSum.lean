import Kpz.ThermalTransport.ColourBlock

/-!
# Uniform sum over all occupied blocks

The number of exceptional blocks is at most the number of distinguished
sites. All remaining blocks have a quadratic cost, so their product is
bounded when the activity is at most the inverse square root of the
number of physical sites.
-/

noncomputable section
open Finset Real

namespace Kpz.ThermalTransport.Difference

variable {ι : Type*} [DecidableEq ι] {C E b : Finset ι}
    {L : List (Finset ι)} {q : ℝ} {l : ℕ}

theorem intersecting_length (hd : L.Pairwise Disjoint)
    (hc : ∀ b ∈ L, ¬Disjoint C b) :
    L.length ≤ C.card := by
  induction L generalizing C with
  | nil => simp
  | cons b L ih =>
    obtain ⟨hb,hL⟩ := List.pairwise_cons.mp hd
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp (hc b (by simp))
    have h : ∀ c ∈ L, ¬Disjoint (C.erase i) c := by
      intro c h
      obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp (hc c (by simp [h]))
      refine not_disjoint_iff.mpr ⟨j,mem_erase.mpr ⟨?_,hj⟩,hj'⟩
      rintro rfl
      exact disjoint_left.mp (hb c h) hi' hj'
    have hc' := ih hL h
    rw [card_erase_of_mem hi] at hc'
    have hpos := card_pos.mpr (show C.Nonempty from ⟨i,hi⟩)
    rw [List.length_cons]
    omega

def special (C : Finset ι) (L : List (Finset ι)) :=
  (L.filter fun b => decide (¬Disjoint C b)).length

theorem special_le (C : Finset ι) (hd : L.Pairwise Disjoint) : special C L ≤ C.card :=
  intersecting_length (hd.filter _) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem pairs_nonneg (C E : Finset ι) (L : List (Finset ι)) (hq : 0 ≤ q) :
    0 ≤ pairSum q C E L :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pow_nonneg hq _

theorem pair_sum_bound (C : Finset ι) (hd : L.Pairwise Disjoint)
    (hc : ∀ i ∈ E, ∃ b ∈ L, i ∈ b) (hb : ∀ b ∈ L, b.card ≤ l)
    (hq : 0 ≤ q) (ha : activity l q ≤ 1) :
    pairSum q C E L ≤ exp (L.length * (activity l q^2 * exp 1) + special C L) := by
  induction L generalizing E with
  | nil =>
    have he : E = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      simpa using hc i hi
    simp [pairSum,pairWeight,gains,he,special]
  | cons b L ih =>
    obtain ⟨hb',hL⟩ := List.pairwise_cons.mp hd
    have hrest : ∀ i ∈ E \ b, ∃ c ∈ L, i ∈ c := by
      intro i hi
      obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
      obtain ⟨c,hc',hi⟩ := hc i hi
      exact ⟨c,(List.mem_cons.mp hc').resolve_left (fun h => hi' (h ▸ hi)),hi⟩
    have htail := ih hL hrest (fun c h => hb c (by simp [h]))
    have hhead : pairSum q C (E ∩ b) [b] ≤
        exp (activity l q^2 * exp 1 + if Disjoint C b then 0 else 1) := by
      have hl := hb b (by simp)
      by_cases hs : Disjoint C b
      · rw [ite_eq_left hs,add_zero]
        exact ordinary_block hs inter_subset_right hl hq ha
      rw [ite_eq_right hs]
      exact (any_block _ _ ((card_le_card inter_subset_right).trans hl) hq ha).trans
        (exp_le_exp.mpr (le_add_of_nonneg_left (by positivity)))
    rw [pair_sum_split q C E hb']
    refine (mul_le_mul hhead htail (pairs_nonneg _ _ _ hq) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    congr 1
    by_cases hs : Disjoint C b <;> simp [special,hs] <;> ring

def sumConstant := exp (exp 1 + 3)

theorem sumConstant_pos : 0 < sumConstant := exp_pos _

theorem uniform_pairs {n : ℕ} {C : Finset (Fin n)} {L : List (Finset (Fin n))}
    (hc : C.card ≤ 3) (hd : L.Pairwise Disjoint)
    (hn : ∀ b ∈ L, b.Nonempty) (he : ∀ i, ∃ b ∈ L, i ∈ b)
    (hb : ∀ b ∈ L, b.card ≤ l) (h₀ : 1 ≤ n)
    (hq : 0 ≤ q) (ha : activity l q * sqrt n ≤ 1) :
    pairSum q C univ L ≤ sumConstant := by
  have hx := activity_nonneg l hq
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast h₀
  have h₂ : activity l q ≤ 1 := (le_mul_of_one_le_right hx (one_le_sqrt.mpr h₁)).trans ha
  have h₃ := pow_le_one₀ (mul_nonneg hx (sqrt_nonneg _)) ha (n := 2)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),mul_comm] at h₃
  have hl : L.length ≤ n := by
    have ht := intersecting_length (C := univ) hd (fun b h => by
      obtain ⟨i,hi⟩ := hn b h
      exact not_disjoint_iff.mpr ⟨i,mem_univ _,hi⟩)
    simpa using ht
  refine (pair_sum_bound C hd (fun i _ => he i) hb hq h₂).trans (exp_le_exp.mpr ?_)
  rw [← mul_assoc]
  refine add_le_add (mul_le_of_le_one_left (exp_pos _).le ?_) ?_
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (sq_nonneg _)).trans h₃
  · exact_mod_cast (special_le C hd).trans hc

end Kpz.ThermalTransport.Difference
