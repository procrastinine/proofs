module

public import Monitored.Pivotal
public import Monitored.ScheduleLimit

/-!
# A one-annulus criterion for equivalence of the two ensembles

All probabilities in the criterion are under independent bonds.
The event for a single point allows arbitrary settings on both
sides of the annulus and keeps every sampled bond in it.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

open Filter Topology

variable {E : Type*} {s : Finset E}

def annulus (d : Distance E) (a : Scales) (s : Finset E) (n : ℕ)
    (f : Config E → ℝ) (i : ℕ × (ℕ × E)) (x : Config E) :=
  flag (canPivot s n f i.2 (d.stack.ringAt a.B i) x)

def Single (d : Distance E) (a : Scales) (L : List (Layer s)) (f : Config E → ℝ) :=
  ∀ i : ℕ × (ℕ × E), i.1 < Nat.log a.B s.card → i.2.1 < L.length → i.2.2 ∈ s →
    product L (annulus d a s L.length f i) ≤ 1 / a.β

variable [DecidableEq E] {d : Distance E} {a : Scales} {L : List (Layer s)}
    {f : Config E → ℝ}

/-- The local estimate supplies all joint pivotal estimates. -/
theorem Single.pattern (h : Single d a L f) {l : Pattern E} (hl : l ∈ patterns s L.length) :
    influence L l f ≤ armWeight (a.decay.kernel d.δ) (a.decay.q s.card) l := by
  apply le_trans _ (d.cost_pattern s.card a hl)
  apply le_trans _ (d.stack.tests_weight a s.card (marks l))
  let G (i : ℕ × (ℕ × E)) := canPivot s L.length f i.2 (d.stack.ringAt a.B i)
  refine local_tests (G := G) (W := d.stack.ringAt a.B)
    (fun _ hi _ hj hne z hu hv => d.stack.ring_disjoint a.base hi hj hne z ⟨hu,hv⟩)
    (fun i _ => canPivot_local _ _ _ _ _) ?_ ?_
  · intro i hi
    obtain ⟨hi',hn⟩ := (d.stack.mem_tests).mp hi
    have hm := d.stack.subset _ _ ((d.stack.mem_isolated).mp hn).1
    exact h i hi' ((mark_lt hm).trans_eq (length_eq hl)) (mark_bond hl hm)
  · intro x hx hj i hi
    have hn := ((d.stack.mem_isolated).mp ((d.stack.mem_tests).mp hi).2)
    apply joint_local hl hx hj (d.stack.subset _ _ hn.1)
    intro z hz hc
    obtain ⟨h₁,h₂⟩ := hc
    rcases hn.2 z hz with h' | h' <;> omega

/-- The error in any bounded test under its single-annulus hypothesis.
The estimate is uniform over the functions and the budget types. -/
theorem Scales.compare (a : Scales) (m : ℕ) {K : ℕ} (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ (s : Finset E), s.card = N →
      ∀ (d : Distance E), Decay.multiplicity d.δ s m →
      ∀ (L : List (Layer s)), L.length ≤ K*N →
      ∀ (f : Config E → ℝ), (∀ x, |f x| ≤ 1) → Single d a L f →
      |scheduled L f - product L f| ≤ a.decay.bound m K N := by
  filter_upwards [a.decay.compare (E := E) m hK] with n hn
  intro s hs d hd L hL f hf h
  subst n
  exact hn s rfl d.δ hd L hL f hf (fun _ hl => h.pattern hl)

theorem Scales.equivalent (a : Scales) (m : ℕ) {K : ℕ} (hK : 0 < K)
    (s : ℕ → Finset E) (d : ℕ → Distance E)
    (L : (n : ℕ) → List (Layer (s n))) (f : ℕ → Config E → ℝ)
    (hs : ∀ᶠ n in atTop, (s n).card = n)
    (hd : ∀ᶠ n in atTop, Decay.multiplicity (d n).δ (s n) m)
    (hL : ∀ᶠ n in atTop, (L n).length ≤ K*n)
    (hf : ∀ᶠ n in atTop, ∀ x, |f n x| ≤ 1)
    (h : ∀ᶠ n in atTop, Single (d n) a (L n) (f n)) :
    Tendsto (fun n => scheduled (L n) (f n) - product (L n) (f n)) atTop (𝓝 0) := by
  refine a.decay.equivalent m hK s (fun n => (d n).δ) L f hs hd hL hf ?_
  filter_upwards [h,hs] with n hn hc
  intro l hl
  exact (hn.pattern hl).trans_eq (congrArg (fun z => armWeight (a.decay.kernel (d n).δ)
    (a.decay.q z) l) hc)

end Monitored.Row
