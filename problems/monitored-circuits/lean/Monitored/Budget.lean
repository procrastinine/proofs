module

public import Monitored.Bernoulli

/-!
# Exact budgets versus independent bonds at matched density

For an exchangeable row whose count is smaller in convex order,
the correction is a sum of mixed differences on ordered pairs
of distinct bonds. Each coefficient depends only on the number
of occupied bonds off the pair, and has one sign.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored.Row

variable {E : Type*} [DecidableEq E] {s : Finset E} {p : ℝ} {n : ℕ} {P : Dist}

/-- Iterate over ordered pairs of distinct bonds. -/
def correction (s : Finset E) (p : ℝ) (d : ℕ → ℝ) (f : Finset E → ℝ) :=
  ∑ e ∈ s, ∑ i ∈ s.erase e, independent ((s.erase e).erase i) p
    (fun t => d t.card * change i (change e f) t)

theorem correction_eq (hs : s.card = n+2) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (d : ℕ → ℝ) (f : Finset E → ℝ) :
    correction s p d f =
      ∑ j ∈ range (n+1), bin p n (point j) * (d j *
        ((n+1:ℝ)*(n+2:ℝ)*diff (diff (level s f)) j)) := by
  unfold correction
  have he (e : E) (he : e ∈ s) (i : E) (hi : i ∈ s.erase e) :=
    independent_scaled (size_erase (size_erase hs he) hi) hp hp' d (change i (change e f))
  rw [sum_congr rfl (fun e h => sum_congr rfl (he e h))]
  simp_rw [sum_comm (s := _ ) (t := range (n+1))]
  apply sum_congr rfl
  intro j hj
  rw [← second hs (Nat.le_of_lt_succ (mem_range.mp hj)) f]
  simp only [mul_sum]

theorem Concentrated.budget (hs : s.card = n+2) (h : Concentrated (n+2) p P) :
    ∃ d : ℕ → ℝ, (∀ k ≤ n, 0 ≤ d k ∧ d k ≤ p*(1-p)/(n+2:ℝ)) ∧
      ∀ f : Finset E → ℝ, independent s p f - P (level s f) = correction s p d f := by
  refine ⟨densityLoss n p P, fun k hk => ⟨(h.loss hk).1, (h.loss hk).2.1⟩, ?_⟩
  intro f
  rw [correction_eq hs h.nonneg h.le_one, independent_mix s h.nonneg h.le_one, hs, h.expansion]
  refine sum_congr rfl fun j hj => ?_
  rw [(h.loss (Nat.le_of_lt_succ (mem_range.mp hj))).2.2]
  ring

/-- A uniform fixed-size subset. -/
theorem measurement_budget (hs : s.card = n+2) {m : ℕ} (hm : m ≤ n+2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hmean : (m:ℝ) = (n+2:ℝ)*p) :
    ∃ d : ℕ → ℝ, (∀ k ≤ n, 0 ≤ d k ∧ d k ≤ p*(1-p)/(n+2:ℝ)) ∧
      ∀ f : Finset E → ℝ, independent s p f - level s f m = correction s p d f :=
  (concentrated_fixed hm hp hp' (by push_cast; exact hmean)).budget hs

/-- Insert one chosen bond, leaving previously occupied bonds present.
The probability of choosing any one specified bond is b. -/
def draw (s : Finset E) (b : ℝ) (f : Finset E → ℝ) (t : Finset E) :=
  f t + b * ∑ e ∈ s, change e f t

theorem draw_mixture (s : Finset E) (b : ℝ) (f : Finset E → ℝ) (t : Finset E) :
    draw s b f t = (1-s.card*b) * f t + ∑ e ∈ s, b * f (insert e t) := by
  rw [draw]
  simp only [change, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  ring

theorem draw_sum (s : Finset E) (k : ℕ) (f : Finset E → ℝ) :
    ∑ t ∈ s.powersetCard k, ∑ e ∈ s, change e f t =
    ((k+1:ℕ):ℝ) * ∑ t ∈ s.powersetCard (k+1), f t -
    ((s.card-k:ℕ):ℝ) * ∑ t ∈ s.powersetCard k, f t := by
  rw [sum_comm, ← withOne s k f, ← without s k f, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  have he : (s.erase e).powersetCard k = (s.powersetCard k).filter (e ∉ ·) := by
    ext t
    simp [mem_powersetCard, subset_erase, and_assoc, and_comm]
  rw [← sum_sub_distrib, he, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : e ∈ t <;> simp [change, h]

theorem level_draw (s : Finset E) (b : ℝ) (f : Finset E → ℝ) (k : ℕ) (hk : k ≤ s.card) :
    level s (draw s b f) k = step (fresh s.card b) (level s f) k := by
  rw [level]
  simp only [draw, sum_add_distrib, ← mul_sum, draw_sum]
  unfold step diff fresh level
  rcases eq_or_lt_of_le hk with he | he
  · rw [he, powersetCard_eq_empty.mpr (Nat.lt_succ_self _)]
    simp
  have ha : (s.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hb : (s.card.choose (k+1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos he).ne'
  have hprev : s.card - 1 + 1 = s.card := by omega
  have h₁ := Nat.add_one_mul_choose_eq (s.card-1) k
  have h₂ := Nat.choose_mul_succ_eq (s.card-1) k
  rw [hprev] at h₁ h₂
  have h₃ : (s.card.choose k : ℝ) * ((s.card-k:ℕ):ℝ) =
      (s.card.choose (k+1) : ℝ) * ((k+1:ℕ):ℝ) := by
    exact_mod_cast (h₂.symm.trans ((Nat.mul_comm ..).trans h₁))
  rw [Nat.cast_sub hk] at h₃ ⊢
  field_simp
  linear_combination -(b * ∑ t ∈ s.powersetCard (k+1), f t) * h₃

def drawings (s : Finset E) : List ℝ → (Finset E → ℝ) → ℝ
  | [], f => f ∅
  | b::L, f => drawings s L (draw s b f)

theorem drawings_eq (hs : s.card = n+1) (L : List ℝ)
    (hb : ∀ b ∈ L, 0 ≤ b ∧ (n+1:ℝ)*b ≤ 1) (f : Finset E → ℝ) :
    drawings s L f = occupied (n+1) L (level s f) := by
  induction L generalizing f with
  | nil => simp [drawings, occupied, level, powersetCard_zero]
  | cons b L ih =>
    have hb' := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    rw [drawings, occupied, ih hb']
    apply (concentrated_occupied L hb').toLaw.congr
    intro k hk
    rw [level_draw s b f k (hs.symm ▸ hk), hs]

/-- Every draw may have a different chance of skipping the row.
There is no independence assumption on the resulting occupancies. -/
theorem gate_budget (hs : s.card = n+2) (L : List ℝ)
    (hb : ∀ b ∈ L, 0 ≤ b ∧ (n+2:ℝ)*b ≤ 1) :
    let q := density L
    ∃ d : ℕ → ℝ, (∀ k ≤ n, 0 ≤ d k ∧ d k ≤ q*(1-q)/(n+2:ℝ)) ∧
      ∀ f : Finset E → ℝ, independent s q f - drawings s L f = correction s q d f := by
  have hb' : ∀ b ∈ L, 0 ≤ b ∧ ((n+1:ℕ)+1:ℝ)*b ≤ 1 := by
    push_cast
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    exact hb
  obtain ⟨d,hd,he⟩ := (concentrated_occupied L hb').budget hs
  refine ⟨d,hd,fun f => ?_⟩
  rw [drawings_eq hs L hb']
  exact he f

end Monitored.Row
