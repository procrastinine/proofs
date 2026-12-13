module

public import Monitored.PatchEnergy
public import Mathlib.Data.Bool.Basic

/-!
# The slowdown for an arrow between two bits
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Clock

namespace Arrow

abbrev Rule := Bool × Bool → Bool

def pivotal (q : Rule) (y : Bool) := q (true,y) ≠ q (false,y)
def remains (q : Rule) := pivotal q false ∧ pivotal q true
def swap (q : Rule) : Rule := q ∘ Prod.swap

def demand (p : ℝ) (q : Rule) :=
  (1-p) * flag (pivotal q false) + p * flag (pivotal q true)

def differs (q : Rule) := flag (q (true,false) ≠ q (false,true))

/-- With one bit at each end of the arrow, it changes the output precisely
when just one end is decisive at either setting of the other. -/
theorem split {q : Rule} (h : Monotone q) :
    differs q = flag (remains q) + flag (remains (swap q)) := by
  have h₁ : q (false,false) ≤ q (true,false) := h (by decide)
  have h₂ : q (false,false) ≤ q (false,true) := h (by decide)
  have h₃ : q (false,true) ≤ q (true,true) := h (by decide)
  have h₄ : q (true,false) ≤ q (true,true) := h (by decide)
  cases h₅ : q (false,false) <;> cases h₆ : q (true,false) <;>
    cases h₇ : q (false,true) <;> cases h₈ : q (true,true) <;>
    simp_all [Bool.le_iff_imp,differs,remains,pivotal,swap,flag]

theorem demand_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (q : Rule) :
    flag (remains q) ≤ demand p q ∧ demand p q ≤ 1 := by
  have h (i : Bool) : flag (remains q) ≤ flag (pivotal q i) := by
    by_cases hr : remains q
    · cases i <;> simp [flag_true hr,flag_true hr.1,flag_true hr.2]
    · rw [flag_false hr]; exact flag_nonneg _
  unfold demand
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left (h true) hp]
  · linarith only [mul_le_mul_of_nonneg_left (flag_le (pivotal q false)) (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left (flag_le (pivotal q true)) hp]

variable {A : Type*} [Fintype A] (w : A → ℝ) (p : ℝ) (q : A → Rule)

def turn := ∑ i, w i * flag (remains (q i))
def total := ∑ i, w i * demand p (q i)
def speed := turn w q / total w p q

theorem turn_bounds (hw : ∀ i, 0 ≤ w i) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ turn w q ∧ turn w q ≤ total w p q :=
  ⟨sum_nonneg fun i _ => mul_nonneg (hw i) (flag_nonneg _),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (demand_bounds hp hp' (q i)).1 (hw i)⟩

theorem speed_bounds (hw : ∀ i, 0 ≤ w i) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ speed w p q ∧ speed w p q ≤ 1 ∧ speed w p q * total w p q = turn w q := by
  obtain ⟨ht,hu⟩ := turn_bounds w p q hw hp hp'
  unfold speed
  by_cases h : total w p q = 0
  · rw [h] at hu
    simp [h,le_antisymm hu ht]
  have hv := lt_of_le_of_ne (ht.trans hu) (Ne.symm h)
  exact ⟨div_nonneg ht hv.le,(div_le_one hv).mpr hu,div_mul_cancel₀ _ h⟩

def arrowEnergy := p * (1-p) / 2 * ∑ i, w i * differs (q i)

def refreshEnergy := p * (1-p) * total w p q

theorem two_rates (hw : ∀ i, 0 ≤ w i) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : ∀ i, Monotone (q i)) :
    arrowEnergy w p q =
      (speed w p q * refreshEnergy w p q +
        speed w p (swap ∘ q) * refreshEnergy w p (swap ∘ q)) / 2 := by
  have ha (v : A → Rule) :
      speed w p v * refreshEnergy w p v = p * (1-p) * turn w v := by
    rw [refreshEnergy,mul_left_comm,(speed_bounds w p v hw hp hp').2.2]
  rw [ha,ha]
  simp only [arrowEnergy,turn,Function.comp_apply,split (hq _),mul_add,sum_add_distrib]
  ring

end Arrow

end Monitored.Clock
