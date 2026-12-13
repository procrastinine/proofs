module

public import Quench.FK.Involution
public import Quench.FK.Order

/-!
# The cost of a winding cluster

In the untwisted law the winding event at the mark gives an upper bound.
For a lower bound use the increasing event on which every further opening
of edges keeps all odd clusters joined. Positive association then separates
the two probabilities.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts

variable {V E C : Type*}

namespace Seam

variable (s : Seam C) (ends : E → V × V) (χ : E → Bool) (T : Finset E) (x : V)

/-- Indicator of odd winding at a designated vertex. -/
def winds (ω : Finset E) : ℝ := if s.odd ends χ ω x then 1 else 0

/-- The event that odd clusters cannot be disjoint, even if more edges
open. In two dimensions a transverse winding can enforce this event. -/
def joined (ω : Finset E) : ℝ := if
    ∀ η, ω ⊆ η → η ⊆ T → ∀ y z, s.odd ends χ η y → s.odd ends χ η z → links ends η y z
    then 1 else 0

theorem winds_mono : Monotone (s.winds ends χ x) := by
  intro ω η h
  by_cases hω : s.odd ends χ ω x
  · simp [winds, hω, s.odd_mono ends χ h hω]
  unfold winds
  split_ifs <;> simp_all only [zero_le_one, le_refl]

theorem joined_mono : Monotone (s.joined ends χ T) := by
  intro ω η h
  unfold joined
  split
  · rename_i hω
    rw [ite_eq_left (fun ξ hi => hω ξ (h.trans hi))]
  split <;> simp

variable [Fintype C] [Nonempty C] [Fintype V]

def factor := s.fixedCount / q C

omit [Fintype V] in
theorem factor_mem : s.factor ∈ Set.Icc (0 : ℝ) 1 := by
  have hq : 0 < q C := by simp [q, Fintype.card_pos]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => by split <;> simp) hq.le,
    (div_le_one hq).mpr ?_⟩
  simpa [fixedCount, q] using sum_le_sum (s := univ) (fun a (_ : a ∈ (univ : Finset C)) =>
    show (if s.g a = a then (1 : ℝ) else 0) ≤ 1 by split <;> simp)

/-- Relative cluster multiplicity, with the spin constrained to wind. -/
def marked (ω : Finset E) :=
  s.winds ends χ x ω * s.factor ^ s.winding ends χ ω

theorem marked_nonneg (ω : Finset E) : 0 ≤ s.marked ends χ x ω := by
  apply mul_nonneg _ (pow_nonneg s.factor_mem.1 _)
  unfold winds
  split <;> simp

theorem marked_upper (ω : Finset E) :
    s.marked ends χ x ω ≤ s.factor * s.winds ends χ x ω := by
  rw [marked]
  by_cases h : s.odd ends χ ω x
  · simp only [winds, ite_eq_left h, one_mul, mul_one]
    simpa only [pow_one] using pow_le_pow_of_le_one s.factor_mem.1 s.factor_mem.2
      (show 1 ≤ s.winding ends χ ω from s.winding_pos ends χ ω h)
  simp [winds, h]

theorem marked_lower {ω : Finset E} (h : ω ⊆ T) :
    s.factor * (s.winds ends χ x ω * s.joined ends χ T ω) ≤ s.marked ends χ x ω := by
  unfold joined
  split
  · rename_i hj
    by_cases hx : s.odd ends χ ω x
    · have hu := s.winding_one ends χ ω hx (fun y hy => hj ω le_rfl h y x hy hx)
      simp [marked, hu, mul_comm]
    simp [marked, winds, hx]
  simpa using s.marked_nonneg ends χ x ω

variable (P : Model V E)

theorem lower [DecidableEq E] :
    s.factor * (P.mean ⊥ T (s.winds P.ends χ x) * P.mean ⊥ T (s.joined P.ends χ T)) ≤
      P.mean ⊥ T (s.marked P.ends χ x) := by
  refine (mul_le_mul_of_nonneg_left
    (P.association T ⊥ (s.winds_mono _ _ _) (s.joined_mono _ _ _)) s.factor_mem.1).trans ?_
  rw [← Model.mean_mul]
  exact P.mean_mono _ _ fun _ h => s.marked_lower _ _ _ _ h

theorem upper :
    P.mean ⊥ T (s.marked P.ends χ x) ≤ s.factor * P.mean ⊥ T (s.winds P.ends χ x) := by
  rw [← Model.mean_mul]
  exact P.mean_mono _ _ fun ω _ => s.marked_upper _ _ _ ω

variable [DecidableEq C] [DecidableEq V]

theorem twist_partition (hq : P.q = q C) :
    P.twistTotal (s.twist χ) T (fun _ : V → C => 1) =
      P.Z ⊥ T * P.mean ⊥ T (fun ω => s.factor ^ s.winding P.ends χ ω) := by
  rw [Model.twist_total, Model.Z_mean]
  refine sum_congr rfl fun ω _ => ?_
  rw [Walk.total_one, s.partition, Model.weight, bot_sup_eq, hq, mul_assoc]
  rfl

theorem twist_mark (hq : P.q = q C) (f : C → ℝ) (m : ℝ) (hf : ∑ a, f a = 0)
    (hinv : ∀ a, f (s.g a) = f a)
    (hm : (∑ a, if s.g a = a then f a else 0) = m * s.fixedCount) :
    P.twistTotal (s.twist χ) T (fun c => f (c x)) =
      P.Z ⊥ T * (m * P.mean ⊥ T (s.marked P.ends χ x)) := by
  rw [Model.twist_total, ← Model.mean_mul, Model.Z_mean]
  refine sum_congr rfl fun ω _ => ?_
  rw [s.mark _ _ _ _ f m hf hinv (by
      rw [← hm]
      exact sum_congr rfl fun a _ => by split <;> simp_all), s.partition, Model.weight, bot_sup_eq, hq]
  simp only [marked, factor, winds]
  split <;> ring

end Seam

end Quench.FK
