import Gacs.Resolution
import Gacs.Quantum

/-!
# The multiscale bound for a circuit

This specializes the resolution recursion to the output vector of a dilated
circuit. Witnesses can be walks, or the branching sets from a hierarchy. The
covering, incidence and cost estimates for the chosen family are inputs.
-/

open Real MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace Gacs.Hybrid

variable {Ω : Type*} [Fintype Ω]

theorem select_union_le {ι : Type*} (v : Ket Ω) (B : Set Ω)
    (s : Finset ι) (f : ι → Set Ω) (h : ∀ a ∈ B, ∃ i ∈ s, a ∈ f i) :
    ‖select B v‖ ≤ ∑ i ∈ s, ‖select (f i) v‖ := by
  classical
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun i _ => norm_nonneg _)
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun i (_ : i ∈ s) =>
    norm_nonneg (select (f i) v))
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a ∈ B
  · obtain ⟨i, hi, hia⟩ := h a ha
    refine le_trans (b := ‖select (f i) v a‖ ^ 2) ?_
      (Finset.single_le_sum (f := fun j => ‖select (f j) v a‖ ^ 2)
        (fun _ _ => sq_nonneg _) hi)
    simp [select_apply, ha, hia]
  · simp only [select_apply, ha, ite_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _

namespace Experiment

variable {X S : Type*} {F : ℕ → Step X S} [DecidableEq Ω]
  {w : Wiring X S Ω F} {ξ : X → S} (e : Experiment w ξ)

/-- The ordinary and hybrid output amplitudes provide the expansion required in
the resolution argument, with violations read on exactly the same records as
for the product bound. -/
def records : RecordBound (ℕ × X) Ω where
  gates := Finset.range w.n
  near := w.relevant
  sub := fun u i hi => Finset.mem_range.mpr (w.relevant_lt u i hi)
  fails := fun a => violSetT F (w.history ξ a)
  b := fun i => if i < w.n then (e.c.cost i : ℝ) else 1
  nonneg := fun i => by split <;> simp
  amp B L D := ‖select B (e.c.run L D e.v w.n)‖
  pos := fun _ _ _ => norm_nonneg _
  norm B L D hd := by
    have h := (e.c.expansion w.n e.v (select B) (select_le B)).bound L D hd
    simp only [Circuit.expansion, e.initial, one_mul] at h
    have hc := NNReal.coe_le_coe.mpr h
    simpa [NNReal.coe_prod, apply_ite] using hc
  split B L D i h hi hj := by
    have ht := (e.c.expansion w.n e.v (select B) (select_le B)).split L D i h hi hj
    exact_mod_cast ht
  union := fun B _ _ s f => select_union_le _ B s f
  zero B L D hld he := by
    classical
    apply norm_eq_zero.mpr
    ext a
    rw [select_apply]
    split
    · rename_i ha
      change e.c.run L D e.v w.n a = 0
      by_contra hn
      obtain ⟨u, hu, h⟩ := he a ha
      obtain ⟨b, hb, h₀, hp⟩ := e.c.path hn
      refine e.supported_correct u b h₀ (fun i hi => e.c.entry_gate (hp i hi))
        (fun i hi => ?_) (by rwa [hb])
      have hd := Finset.disjoint_left.mp hld (h hi)
      simpa [Circuit.gate, hd, h hi] using hp i (w.relevant_lt u i hi)
    · rfl

/-- A finite sequence of scales bounds the Born mass of an event. This estimate
does not require that the product bound hold at any fixed rate below one. -/
theorem multiscale_output
    {G : Set (Finset (ℕ × X))} (q : ℕ → ℕ) (s loss : ℕ → ℝ)
    (hq : q 0 = 0) (hs : ∀ j, 0 ≤ s j) (hdec : ∀ j, s (j+1) ≤ s j)
    (d : ∀ j, e.records.Scale G (q j) (q (j+1)) (s (j+1)) (loss j)) (j : ℕ)
    (W : Finset (ℕ × X)) {l : ℝ} {B : Set Ω} (he : e.records.Event G W l B) :
    ‖select B e.output‖ ^ 2 ≤
      (exp (s j * ((∑ t ∈ Finset.range j, loss t) - l)) +
        ∑ i ∈ e.records.bin W ∅ (q j), (e.c.cost i : ℝ)) ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h := e.records.tail (e.records.multiscale q s loss hq hs hdec d j) W he
  refine h.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl ?_))
  intro i hi
  have hn : i < w.n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  simp [records, hn]

end Experiment
end Gacs.Hybrid
