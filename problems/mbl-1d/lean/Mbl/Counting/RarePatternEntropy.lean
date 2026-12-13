module

public import Mbl.Counting.RarePattern

/-!
# From the mean Schmidt weight at a selected cut to min-entropy

At every cut a power estimate on the mean bounds the fraction of
vectors with low min-entropy. Summing over the cuts and reversing the
two sums gives a bound on the fraction of vectors that have low
min-entropy at many cuts. None of the bounds require random bases.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.RarePattern

open Finset Real

variable {ι α : Type*} {t : Finset ι} {s : Finset α} {w : ι → ℝ}
    {x c a b C L δ : ℝ}

/-- The indices where the Schmidt weight is at least x to the power −a. -/
def large (t : Finset ι) (w : ι → ℝ) (x a : ℝ) := t.filter fun i => x^(-a) ≤ w i

/-- Outside this set the min-entropy exceeds a log x. -/
theorem entropy {i : ι} (hi : i ∈ t) (hx : 0 < x) (hw : 0 < w i) :
    i ∉ large t w x a ↔ a * log x < - log (w i) := by
  simp only [large,mem_filter,hi,true_and,not_le]
  rw [← log_lt_log_iff hw (rpow_pos_of_pos hx _),log_rpow hx]
  constructor <;> intro h <;> linarith

private theorem count_markov {f : ι → ℝ} {r : ℝ} (hf : ∀ i ∈ t, 0 ≤ f i) :
    ((t.filter fun i => r ≤ f i).card:ℝ) * r ≤ ∑ i ∈ t, f i := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g := f) fun i hi => (mem_filter.mp hi).2)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hf i hi)

private theorem count_bound (hx : 0 < x) (hw : ∀ i ∈ t, 0 ≤ w i)
    (hm : ∑ i ∈ t, w i ≤ t.card * (C*x^(-c))) :
    ((large t w x a).card : ℝ) ≤ t.card * (C*x^(-(c-a))) := by
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hx (-a))
  rw [mul_assoc, mul_assoc, ← rpow_add hx, show -(c-a) + -a = -c by ring]
  exact (count_markov hw).trans hm

/-- The exceptional fraction at any one cut. The same estimate can be
used for the cuts of one vector by interchanging the roles of indices. -/
theorem fraction (ht : t.Nonempty) (hx : 0 < x) (hw : ∀ i ∈ t, 0 ≤ w i)
    (hm : (∑ i ∈ t, w i) / t.card ≤ C*x^(-c)) :
    ((large t w x a).card : ℝ) / t.card ≤ C*x^(-(c-a)) := by
  have hp : 0 < (t.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  rw [div_le_iff₀ hp,mul_comm] at hm ⊢
  exact count_bound hx hw hm

/-- At a vector with small average squared weight, all but the indicated
fraction of cuts have min-entropy above a log x. -/
theorem square_fraction (ht : t.Nonempty) (hx : 0 < x)
    (hm : (∑ i ∈ t, (w i)^2) / t.card ≤ C*x^(-c)) :
    ((large t w x a).card : ℝ) / t.card ≤ C*x^(-(c-2*a)) := by
  have hsub : large t w x a ⊆ large t (fun i => w i ^ 2) x (2*a) := by
    intro i hi
    obtain ⟨hit,hi⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨hit,?_⟩
    rw [show -(2*a) = -a + -a by ring,rpow_add hx,← sq]
    exact pow_le_pow_left₀ (rpow_pos_of_pos hx _).le hi _
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
    (Nat.cast_nonneg _)).trans ?_
  exact fraction ht hx (fun i _ => sq_nonneg (w i)) hm

/-- Vectors with at least a fraction x⁻ᵇ of low-entropy cuts. -/
def frequent (s : Finset α) (t : Finset ι) (f : α → ι → ℝ) (x a b : ℝ) :=
  t.filter fun i => x^(-b) ≤ ((large s (fun j => f j i) x a).card : ℝ) / s.card

/-- From simultaneous one-cut estimates on a common family of vectors
we obtain an estimate on vectors with many exceptional cuts. -/
theorem reverse_fraction {f : α → ι → ℝ} (hs : s.Nonempty) (ht : t.Nonempty)
    (hx : 0 < x) (hw : ∀ j ∈ s, ∀ i ∈ t, 0 ≤ f j i)
    (hm : ∀ j ∈ s, (∑ i ∈ t, f j i) / t.card ≤ C*x^(-c)) :
    ((frequent s t f x a b).card : ℝ) / t.card ≤ C*x^(-(c-a-b)) := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hq : 0 < (t.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  let g (i : ι) := ((large s (fun j => f j i) x a).card : ℝ) / s.card
  have hg : (∑ i ∈ t, g i)/t.card ≤ C*x^(-(c-a)) := by
    have he : ∑ i ∈ t, ((large s (fun j => f j i) x a).card : ℝ) =
        ∑ j ∈ s, ((large t (f j) x a).card : ℝ) := by
      simp only [large,← sum_boole]
      exact sum_comm
    unfold g
    rw [← sum_div,he,div_right_comm,div_le_iff₀ hp,mul_comm,← nsmul_eq_mul,← sum_const,sum_div]
    exact sum_le_sum fun j hj => fraction ht hx (hw j hj) (hm j hj)
  exact fraction ht hx (w := g) (fun _ _ => by unfold g; positivity) hg

/-- Translating from the clean length L to the size N of the box costs
at most half the exponent, since L is at least the square root of log N. -/
theorem logarithmic {N : ℝ} (hn : 1 < N) (hL : √(log N) ≤ L)
    (hc : 0 ≤ C) (hδ : 0 ≤ δ) {m : ℝ} (hm : m ≤ C*L^(-δ)) :
    m ≤ C*(log N)^(-(δ/2)) := by
  have hp := log_pos hn
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine (rpow_le_rpow_of_nonpos (sqrt_pos.mpr hp) hL (neg_nonpos.mpr hδ)).trans_eq ?_
  rw [sqrt_eq_rpow,← rpow_mul hp.le,show (1:ℝ)/2 * -δ = -(δ/2) by ring]

/-- The same cuts work for every family satisfying the single-cut mean
bound. The two conclusions give the exceptional fractions per cut and
per vector, respectively. -/
theorem both_fractions {f : α → ι → ℝ} {N : ℝ} (hs : s.Nonempty) (ht : t.Nonempty)
    (hn : 1 < N) (hL : √(log N) ≤ L) (hc : 0 ≤ C) (hδ : 0 ≤ δ)
    (hw : ∀ j ∈ s, ∀ i ∈ t, 0 ≤ f j i)
    (hm : ∀ j ∈ s, (∑ i ∈ t, f j i) / t.card ≤ C*L^(-δ)) (a b : ℝ) :
    (∀ j ∈ s, ((large t (f j) (log N) a).card : ℝ) / t.card ≤ C*(log N)^(-(δ/2-a))) ∧
      ((frequent s t f (log N) a b).card : ℝ) / t.card ≤ C*(log N)^(-(δ/2-a-b)) := by
  have hh (j) (hj : j ∈ s) := logarithmic hn hL hc hδ (hm j hj)
  exact ⟨fun j hj => fraction ht (log_pos hn) (hw j hj) (hh j hj),
    reverse_fraction hs ht (log_pos hn) hw hh⟩

open Filter
open scoped Topology

/-- Allow both the set of cuts and the family of vectors to grow
with the box. Any of the preceding fraction bounds tends to zero
whenever the residual exponent is positive. -/
theorem vanishing {f : ℕ → ℝ} (hc : 0 < c)
    (hf : ∀ᶠ n : ℕ in atTop, 0 ≤ f n ∧ f n ≤ C*(log n)^(-c)) :
    Tendsto f atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop hc).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul C
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (hf.mono fun _ hh => hh.1) (hf.mono fun _ hh => hh.2)

end Mbl.Counting.RarePattern
