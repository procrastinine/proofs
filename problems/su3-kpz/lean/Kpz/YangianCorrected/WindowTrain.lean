import Kpz.YangianCorrected.WindowAccumulation
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The train identity from bounded intervals

Group the terms of the Hamiltonian according to their last site. A
step of the row commutes with all sufficiently early groups, and a new
group commutes with all sufficiently early steps. These two locality
facts imply that the error of one extension of a train is determined
by a bounded interval, even when steps overlap.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Window

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

open Finset

def energy (h : ℕ → ℕ → A) (l n : ℕ) := ∑ i ∈ Ico l n, h l i

structure ShortRange (W : Steps A) (h : ℕ → ℕ → A) (d : ℕ) : Prop where
  site : ∀ ⦃l m j⦄, l ≤ m → m+d ≤ j → h l j = h m j
  early : ∀ ⦃l m i j⦄, l ≤ i → m ≤ j → i+d < j → Commute (W l i : A) (h m j)
  late : ∀ ⦃l m i j⦄, l ≤ i → m ≤ j → i+d < j → Commute (W m j : A) (h l i)

variable {h : ℕ → ℕ → A} {W : Steps A} {l m n k d : ℕ}

omit [CStarRing A] [StarRing A] in
theorem energy_step (h : ℕ → ℕ → A) (hl : l ≤ n) :
    energy h l (n+1) = energy h l n + h l n := by
  rw [energy,energy,sum_Ico_succ_top hl]

omit [CStarRing A] in
theorem ShortRange.energy_end (he : ShortRange W h d) (hl : l ≤ m) (hm : m+d ≤ n) :
    energy h l n - energy h m n = energy h l (m+d) - energy h m (m+d) := by
  have ha : ∑ i ∈ Ico (m+d) n, h l i = ∑ i ∈ Ico (m+d) n, h m i :=
    sum_congr rfl fun i hi => he.site hl (mem_Ico.mp hi).1
  unfold energy
  rw [← sum_Ico_consecutive (f:=h l) (by omega : l ≤ m+d) hm,
    ← sum_Ico_consecutive (f:=h m) (by omega : m ≤ m+d) hm,ha,add_sub_add_right_eq_sub]

omit [CStarRing A] in
theorem ShortRange.energy_commute (he : ShortRange W h d) (hl : l ≤ m) (hm : m+2*d ≤ n) :
    Commute (W m n : A) (energy h l n - energy h m n) := by
  have hf (k : ℕ) : Commute (W m n : A) (energy h k (m+d)) := by
    unfold energy
    apply Commute.sum_right
    intro i hi
    have hk := (mem_Ico.mp hi).2
    exact he.late (mem_Ico.mp hi).1 (by omega : m ≤ n) (by omega : i+d < n)
  rw [he.energy_end hl (by omega : m+d ≤ n)]
  exact (hf l).sub_right (hf m)

def train (W : Steps A) (h : ℕ → ℕ → A) (C E : ℕ → A) (l n : ℕ) :=
  (row W l n : A) * (energy h l n + C l) - (energy h l n + E n) * row W l n

def terminal (W : Steps A) (h : ℕ → ℕ → A) (E : ℕ → A) (l n : ℕ) :=
  (W l n : A) * (energy h l n + E n + conjugate (row W l n) (h l n)) -
    (energy h l n + h l n + E (n+1)) * W l n

omit [CStarRing A] in
theorem conjugate_mul (U : unitary A) (X : A) : conjugate U X * U = (U:A) * X := by
  rw [conjugate,mul_assoc]
  change _ * ((U⁻¹ * U : unitary A) : A) = _
  rw [inv_mul_cancel]
  exact mul_one _

theorem train_step (W : Steps A) (h : ℕ → ℕ → A) (C E : ℕ → A) (hl : l ≤ n) :
    ‖increment (train W h C E) W l n‖ = ‖terminal W h E l n‖ := by
  rw [increment,train,train,row_step _ hl,energy_step _ hl,Submonoid.coe_mul,
    ← CStarRing.norm_mul_coe_unitary (terminal W h E l n) (row W l n),terminal]
  conv_rhs => rw [sub_mul,mul_assoc (W l n : A),add_mul,conjugate_mul]
  congr 1
  noncomm_ring

omit [CStarRing A] in
theorem terminal_eq (hw : Local W d) (he : ShortRange W h d) (E : ℕ → A)
    (hl : l ≤ m) (hm : m+2*d ≤ n) : terminal W h E l n = terminal W h E m n := by
  have hu := he.energy_commute hl hm
  have hv := hw.conjugate_end (X:=h m n) hl hm
    (fun _ _ hi hj => he.early hi (by omega) hj)
  rw [terminal,terminal,hw hl (by omega : m+d ≤ n),he.site hl (by omega : m+d ≤ n),hv]
  linear_combination (norm := noncomm_ring) hu.eq

theorem train_bound_inside {L : ℕ} {ε : ℝ} (hw : Local W d) (he : ShortRange W h d)
    (C E : ℕ → A) (hε : 0 ≤ ε) (hL : L ≤ 2*d)
    (hshort : ∀ a b, l ≤ a → b ≤ n → a + L ≤ b → b ≤ a + 2*d + 1 →
      ‖train W h C E a b‖ ≤ ε)
    (hn : l + L ≤ n) : ‖train W h C E l n‖ ≤ (2 * ((n-l : ℕ):ℝ) + 1) * ε := by
  refine accumulate_inside (U:=W) hε hL hshort ?_ hn
  intro b k j hb hj
  rw [train_step _ _ _ _ (by omega : b ≤ j),train_step _ _ _ _ (by omega : k ≤ j),
    terminal_eq hw he E hb hj.le]

theorem train_bound {L : ℕ} {ε : ℝ} (hw : Local W d) (he : ShortRange W h d)
    (C E : ℕ → A) (hε : 0 ≤ ε) (hL : L ≤ 2*d)
    (hshort : ∀ l n, l + L ≤ n → n ≤ l + 2*d + 1 → ‖train W h C E l n‖ ≤ ε)
    (hn : l + L ≤ n) : ‖train W h C E l n‖ ≤ (2 * ((n-l : ℕ):ℝ) + 1) * ε := by
  exact train_bound_inside hw he C E hε hL (fun a b _ _ => hshort a b) hn

end Window
end Kpz.Yangian.Corrected
