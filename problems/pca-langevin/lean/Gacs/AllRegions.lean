import Gacs.SpatialCost

/-!
# A common exceptional set for every region of a readable row

Message bits need not be indexed by physical sites. An observer in a
region may read any chosen subset of the message, possibly changing it
at each time. A single decrease of the information about the *whole*
message pays for the worst region. This gives simultaneous bounds
without summing over regions, including disconnected regions.

Each step starts with independent local noise on a finite alphabet.
The remaining stochastic kernel can couple the whole row.
-/

noncomputable section
namespace Gacs.Erasure
open Finset Real
open scoped Classical

variable {I A J D : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]

/-- Pay only once at each time, even if several cuts have small information. -/
theorem debit {T : ℕ} (F : ℕ → ℝ) {b gap : ℝ} (h : 0 ≤ F T)
    (decr : ∀ t < T, F (t+1) ≤ F t) (weak : ℕ → Prop) [DecidablePred weak]
    (charge : ∀ t < T, weak t → b * gap ≤ F t - F (t+1)) :
    ((range T).filter weak).card * (b * gap) ≤ F 0 := by
  calc
    _ = ∑ _t ∈ (range T).filter weak, b * gap := by simp
    _ ≤ ∑ t ∈ (range T).filter weak, (F t - F (t+1)) := by
      exact sum_le_sum fun t ht => charge t (mem_range.mp (mem_filter.mp ht).1)
        (mem_filter.mp ht).2
    _ ≤ ∑ t ∈ range T, (F t - F (t+1)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t ht _ =>
        sub_nonneg.mpr (decr t (mem_range.mp ht))
    _ ≤ F 0 := by rw [sum_range_sub']; exact sub_le_self _ h

namespace Incidence

/-- A region decodes `l` letters of the full string, using local randomness if needed. -/
def Decodes (p : (J → Bool) → (I → A) → ℝ) (z : A) (B : Finset I)
    (l : ℕ) (a : ℝ) : Prop :=
  ∃ (S : Finset J) (K : (I → A) → (J → Bool) → ℝ),
    S.card = l ∧ Stochastic K ∧
      ∀ j ∈ S, Bits.error (after (observe p (mask z B)) K) id j ≤ a

theorem Decodes.info {p : (J → Bool) → (I → A) → ℝ} {z : A} {B : Finset I}
    {l : ℕ} {a : ℝ} (h : Decodes p z B l a) (hp : Stochastic p)
    (ha : 0 < a) (ha' : a ≤ 1/2) :
    (l : ℝ) * Bits.rate a ≤ information Bits.fair (observe p (mask z B)) := by
  obtain ⟨S,K,rfl,hK,herr⟩ := h
  have hv := (Bits.fair_ensemble hp).observe (mask z B)
  exact (Bits.readable_on S (hv.prob.after hK) id ha ha' herr).trans
    (information_after hv hK)

/-- No factor for the number of regions. The noise may vary with time,
and its outputs can undergo arbitrary further processing. -/
theorem all_regions {r a : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (ha : 0 < a) (ha' : a ≤ 1/2)
    (σ : ℕ → D → Equiv.Perm I) (P : ℕ → (I → A) → I → A → ℝ)
    (fresh : ℕ → I → A → ℝ) (hP : ∀ t, Local (σ t) (P t) (fresh t) r)
    (K : ℕ → (I → A) → (I → A) → ℝ) (hK : ∀ t, Stochastic (K t))
    (p : ℕ → (J → Bool) → (I → A) → ℝ) (hp : ∀ t, Stochastic (p t))
    (step : ∀ t, p (t+1) = after (after (p t) (parallel (P t))) (K t))
    (z : A) (T k : ℕ) (gap : ℝ)
    (sizes : Finset I → Prop) [DecidablePred sizes] (letters : Finset I → ℕ)
    (hk : ∀ B, sizes B → B.card ≤ k)
    (read : ∀ t < T, ∀ B, sizes B → Decodes (p t) z B (letters B) a) :
    ((range T).filter (fun t => ∃ B, sizes B ∧
      cost (p t) z B ≤ (letters B : ℝ)*Bits.rate a - gap)).card *
      ((r^Fintype.card D)^k * gap) ≤ (Fintype.card J : ℝ)*log 2 := by
  let F := fun t => information Bits.fair (p t)
  have h t := Bits.fair_ensemble (hp t)
  have hp' (t : ℕ) : Stochastic (parallel (P t)) :=
    (Positive.parallel (σ := σ t) (ε := 0)
      ⟨(hP t).normalized, (hP t).reads, fun x i v => ((hP t).normalized x).nonneg i v⟩)
  have second (t : ℕ) : F (t+1) ≤ information Bits.fair (after (p t) (parallel (P t))) := by
    dsimp [F]
    rw [step]
    exact information_after (Bits.fair_ensemble ((hp t).after (hp' t))) (hK t)
  have mono : ∀ t < T, F (t+1) ≤ F t :=
    fun t _ => (second t).trans (information_after (h t) (hp' t))
  have ini : F 0 ≤ (Fintype.card J : ℝ)*log 2 := (information_le (h 0)).trans_eq Bits.fair_entropy
  refine le_trans (debit (b := (r^Fintype.card D)^k) (gap := gap)
    F (information_nonneg (h T)) mono _ ?_) ini
  rintro t ht ⟨B,hB,hM⟩
  have hi := (read t ht B hB).info (hp t) ha ha'
  have hc : gap ≤ information Bits.fair (observe (p t) (mask z B)) -
      cost (p t) z B := by linarith
  have hw := pow_le_pow_of_le_one (pow_nonneg hr (Fintype.card D))
    (pow_le_one₀ hr hr'.le) (hk B hB)
  refine le_trans ?_ (((hP t).loss hr hr' (h t) z B).trans (sub_le_sub_left (second t) _))
  exact (mul_le_mul_of_nonneg_left (le_max_of_le_left hc)
    (pow_nonneg (pow_nonneg hr _) _)).trans
    (mul_le_mul_of_nonneg_right hw (le_max_right _ _))

end Incidence
end Gacs.Erasure
