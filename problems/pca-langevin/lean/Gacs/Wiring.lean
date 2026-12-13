import Gacs.Born
import Gacs.Noise

/-!
# A history for an unmeasured two-bank circuit

In each stage a set of sites is updated. It may be the entire lattice in a finite
system or a slice of a finite backward cone in an infinite system. Each output
is read once, for instance from the central input label of the next gate.
A final read may be taken directly on the output vector. Records, once written,
are isolated. The hypotheses about operations below concern individual matrix
entries, not the probability of a correct gate or of a correct history.
-/

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace Gacs.Hybrid

/-- Operations have indices `0,…,n-1` and act between successive cuts. Stage `t`
starts at `start t`. The stored symbol `live t x` may refer to the same physical
coordinate as `live (t+2) x`. Each update of site `x` in stage `t` is written at
`write t x` and sampled at the input to operation `sample t x` in the next stage
or on the final cut. The ordered stages can include idle gates. -/
structure Wiring (X S Ω : Type*) (F : ℕ → Step X S) where
  n : ℕ
  start : ℕ → ℕ
  first : start 0 = 0
  ordered : Monotone start
  stop : ∀ t, start t ≤ n
  active : ℕ → X → Prop
  inputs : ℕ → X → Finset X
  center : ∀ t x, x ∈ inputs t x
  closed : ∀ t x, active (t+1) x → ∀ y ∈ inputs (t+1) x, active t y
  depends : ∀ t x (a b : X → S), (∀ y ∈ inputs t x, a y = b y) → F t a x = F t b x
  touch : ℕ → X → Prop
  write : ℕ → X → ℕ
  writer : ∀ t x, active t x → start t ≤ write t x ∧ write t x < start (t+1)
  writesHere : ∀ t x, active t x → touch (write t x) x
  sample : ℕ → X → ℕ
  capture : ∀ t x, active t x → start (t+1) ≤ sample t x ∧
    (sample t x < start (t+2) ∨ (sample t x = n ∧ start (t+2) = n))
  readsHere : ∀ t x, active t x → sample t x < n → touch (sample t x) x
  live : ℕ → X → Ω → S
  record : ℕ → X → Ω → S
  final : ∀ t x, active t x → sample t x = n → record t x = live (t+1) x

namespace Wiring

variable {X S Ω : Type*} {F : ℕ → Step X S}
variable (w : Wiring X S Ω F)

/-- The relevant operations for an update touch its arguments in the current stage
or its output in the next stage. -/
def InStage (t i : ℕ) : Prop := w.start t ≤ i ∧ i < w.start (t+1)

def relevant (p : ℕ × X) : Finset ℕ := by
  classical
  exact (Finset.range w.n).filter fun i => w.active p.1 p.2 ∧
    ((w.InStage p.1 i ∧ ∃ y ∈ w.inputs p.1 p.2, w.touch i y) ∨
      (w.InStage (p.1+1) i ∧ w.touch i p.2))

theorem mem_relevant {t i : ℕ} {x : X} : i ∈ w.relevant (t,x) ↔ w.active t x ∧
    ((w.InStage t i ∧ ∃ y ∈ w.inputs t x, w.touch i y) ∨
      (w.InStage (t+1) i ∧ w.touch i x)) := by
  classical
  simp only [relevant, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
  · exact h.2.trans_le (w.stop _)
  · exact h.2.trans_le (w.stop _)

theorem relevant_lt (p : ℕ × X) (i : ℕ) (h : i ∈ w.relevant p) : i < w.n := by
  classical
  exact Finset.mem_range.mp (Finset.mem_filter.mp h).1

/-- Outside the finite experiment, complete the history by using the deterministic
rule. Closure under predecessors makes this completion immaterial to the readouts. -/
def history (ξ : X → S) (a : Ω) : History X S := by
  classical
  exact Nat.rec ξ fun t q x => if w.active t x then w.record t x a else F t q x

@[simp] theorem history_zero (ξ : X → S) (a : Ω) : w.history ξ a 0 = ξ := rfl

theorem history_succ (ξ : X → S) (a : Ω) (t : ℕ) (x : X) [Decidable (w.active t x)] :
    w.history ξ a (t+1) x = if w.active t x then w.record t x a else F t (w.history ξ a t) x := by
  classical
  by_cases h : w.active t x <;> simp [history, h]

theorem history_record (ξ : X → S) (a : Ω) {t : ℕ} {x : X} (h : w.active t x) :
    w.history ξ a (t+1) x = w.record t x a := by
  classical
  simp [history_succ, h]

/-- Constraints at **one** basis entry of an actual or reference gate. In a reference
gate the input bank stays fixed, the output bank changes only at the designated
write, and the capture stores the pre-gate input. A perturbed gate may act arbitrarily
on its support. Neither gate can alter a previously stored record. -/
structure Legal (i : ℕ) (a b : Ω) (ideal : Prop) : Prop where
  hold : ∀ t x, w.InStage t i → (ideal ∨ ¬w.touch i x) → w.live t x b = w.live t x a
  store : ∀ t x, w.active t x → w.InStage t i → w.write t x < i →
    (ideal ∨ ¬w.touch i x) → w.live (t+1) x b = w.live (t+1) x a
  compute : ∀ t x, w.active t x → i = w.write t x → ideal →
    w.live (t+1) x b = F t (fun y => w.live t y a) x
  copy : ∀ t x, w.active t x → i = w.sample t x → ideal →
    w.record t x b = w.live (t+1) x a
  sealed : ∀ t x, w.active t x → w.sample t x < i → w.record t x b = w.record t x a

theorem constant_between {u v : ℕ} (f : ℕ → S) (h : u ≤ v)
    (hf : ∀ i, u ≤ i → i < v → f (i+1) = f i) : f v = f u := by
  induction v, h using Nat.le_induction with
  | base => rfl
  | succ v h ih =>
    rw [hf v h (by omega)]
    exact ih fun i hi hi' => hf i hi (by omega)

/-- Only the input sites used at the first stage need prescribed initial symbols. -/
def Starts (ξ : X → S) (a : Ω) : Prop :=
  ∀ x, w.active 0 x → ∀ y ∈ w.inputs 0 x, w.live 0 y a = ξ y

theorem record_eq {a : ℕ → Ω} {t : ℕ} {x : X} (h : w.active t x)
    {good : ℕ → Prop} (hl : ∀ i < w.n, w.Legal i (a i) (a (i+1)) (good i))
    (hs : w.sample t x < w.n → good (w.sample t x)) :
    w.record t x (a w.n) = w.live (t+1) x (a (w.sample t x)) := by
  rcases (w.capture t x h).2 with hi | hi
  · have hn := hi.trans_le (w.stop _)
    refine (constant_between (fun i => w.record t x (a i)) (Nat.succ_le_of_lt hn)
      (fun i hh hi' => (hl i hi').sealed t x h hh)).trans ?_
    exact (hl _ hn).copy t x h rfl (hs hn)
  · rw [w.final t x h hi.1, hi.1]

/-- Along any path, clean operations near one update force the comparison of its
recorded output to its recorded arguments to succeed. -/
theorem correct {ξ : X → S} {a : ℕ → Ω} {t : ℕ} {x : X}
    (hinit : w.Starts ξ (a 0))
    (hl : ∀ i < w.n, w.Legal i (a i) (a (i+1)) (i ∈ w.relevant (t,x))) :
    (t,x) ∉ violSetT F (w.history ξ (a w.n)) := by
  classical
  rw [mem_violSetT, not_not]
  by_cases h : w.active t x
  case neg => simp [history_succ, h]
  have hw := w.writer t x h
  have hk := hw.2.trans_le (w.stop _)
  have hwc : w.write t x ∈ w.relevant (t,x) := w.mem_relevant.mpr
    ⟨h, Or.inl ⟨hw, x, w.center t x, w.writesHere t x h⟩⟩
  have hq := w.capture t x h
  have hq' : w.sample t x ≤ w.start (t+2) := by
    rcases hq.2 with hs | hs
    · exact hs.le
    · exact le_of_eq (hs.1.trans hs.2.symm)
  have hout : w.live (t+1) x (a (w.start (t+1))) = w.live (t+1) x (a (w.write t x + 1)) := by
    apply constant_between (fun i => w.live (t+1) x (a i)) hw.2
    intro i h₁ h₂
    have hi : w.InStage t i := ⟨hw.1.trans (by omega), h₂⟩
    exact (hl i (h₂.trans_le (w.stop _))).store t x h hi h₁
      (or_iff_not_imp_left.mpr fun hn ht =>
        hn (w.mem_relevant.mpr ⟨h, Or.inl ⟨hi, x, w.center t x, ht⟩⟩))
  have hnext : w.live (t+1) x (a (w.sample t x)) = w.live (t+1) x (a (w.start (t+1))) := by
    apply constant_between (fun i => w.live (t+1) x (a i)) hq.1
    intro i h₁ h₂
    have hi : w.InStage (t+1) i := ⟨h₁, h₂.trans_le hq'⟩
    exact (hl i (hi.2.trans_le (w.stop _))).hold _ _ hi
      (or_iff_not_imp_left.mpr fun hn ht => hn (w.mem_relevant.mpr ⟨h, Or.inr ⟨hi, ht⟩⟩))
  rw [w.history_record ξ _ h, w.record_eq h hl (fun hs =>
    w.mem_relevant.mpr ⟨h, Or.inr ⟨⟨hq.1, hq.2.resolve_right (fun h => (ne_of_lt hs) h.1)⟩, w.readsHere _ _ h hs⟩⟩),
    hnext, hout, (hl _ hk).compute t x h rfl hwc]
  apply w.depends
  intro y hy
  have hc (j : ℕ) (hj : w.start t ≤ j) (hj' : j ≤ w.start (t+1)) :
      w.live t y (a j) = w.live t y (a (w.start t)) := by
    apply constant_between (fun i => w.live t y (a i)) hj
    intro i h₁ h₂
    have hi : w.InStage t i := ⟨h₁, h₂.trans_le hj'⟩
    exact (hl i (hi.2.trans_le (w.stop _))).hold t y hi
      (or_iff_not_imp_left.mpr fun hn ht =>
        hn (w.mem_relevant.mpr ⟨h, Or.inl ⟨hi, y, hy, ht⟩⟩))
  rw [hc _ hw.1 hw.2.le]
  cases t with
  | zero =>
    rw [w.first]
    exact hinit x h y hy
  | succ t =>
    have hp := w.closed t x h y hy
    have hq := w.capture t y hp
    have hs : w.sample t y ≤ w.start (t+2) := hq.2.elim le_of_lt
      (fun he => le_of_eq (he.1.trans he.2.symm))
    rw [w.history_record ξ _ hp, w.record_eq hp hl (fun he =>
      w.mem_relevant.mpr ⟨h, Or.inl ⟨⟨hq.1, hq.2.resolve_right (fun k => (ne_of_lt he) k.1)⟩,
        y, hy, w.readsHere _ _ hp he⟩⟩)]
    exact (hc _ hq.1 hs).symm

end Wiring
end Gacs.Hybrid
