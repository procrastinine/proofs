module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A single leading response to boundary conditions

The two columns H and J represent the change of a reference bond test
and of an arbitrary other observable, divided by the wired to free gap
of the reference. Each row represents an ordered change of boundary.
At successive scales even the number of rows can change.

The row multiplying the previous columns has a common part only when
the new value of H is large enough. Its total weight need not be one.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace Quench.Boundary

structure Rates where
  B : ℝ
  δ : ℝ
  α : ℝ
  B_one : 1 ≤ B
  δ_pos : 0 < δ
  α_pos : 0 < α
  small : 32 * B * δ ≤ 1
  half : α ≤ 1 / 2

namespace Rates

variable (c : Rates)

def r := c.α / (4 * c.B)
def ρ := 1 - c.α / 2

theorem B_pos : 0 < c.B := lt_of_lt_of_le zero_lt_one c.B_one
theorem r_pos : 0 < c.r := div_pos c.α_pos (by have := c.B_pos; positivity)
theorem rate : 3 / 4 ≤ c.ρ := by unfold ρ; linarith [c.half]
theorem rate_pos : 0 < c.ρ := lt_of_lt_of_le (by norm_num) c.rate
theorem rate_lt : c.ρ < 1 := by unfold ρ; linarith [c.α_pos]

theorem balance : c.B * c.r = c.α / 4 := by
  have h := c.B_pos
  unfold r
  field_simp

theorem slack : 3 * c.α * c.δ ≤ c.r / 2 := by
  have hc := mul_le_mul_of_nonneg_left c.small c.r_pos.le
  have h : 32 * c.B * c.δ * c.r = 8 * c.α * c.δ := by
    linarith [congrArg (fun z : ℝ => 32 * c.δ * z) c.balance]
  linarith [mul_pos c.α_pos c.δ_pos]

theorem high {h : ℝ} (hh : 0 ≤ h) :
    (1 - c.α) * h + c.r * (c.B * h + 1/4) ≤ c.ρ * (h + c.r) := by
  have h1 := mul_nonneg c.α_pos.le hh
  have h2 := mul_le_mul_of_nonneg_right c.rate c.r_pos.le
  have h3 : c.r * c.B * h = c.α / 4 * h := by rw [mul_comm c.r, c.balance]
  unfold ρ at *
  linarith [c.r_pos]

theorem low {h : ℝ} (hh : 0 ≤ h) (hd : h ≤ c.δ) :
    h + c.r * (c.B * h + 1/4) + 2 * c.α * h ≤ c.ρ * (h + c.r) := by
  have h1 := mul_nonneg c.α_pos.le hh
  have h2 := mul_le_mul_of_nonneg_right c.rate c.r_pos.le
  have h3 : c.r * c.B * h = c.α / 4 * h := by rw [mul_comm c.r, c.balance]
  have h4 := (mul_le_mul_of_nonneg_left hd (show 0 ≤ 3 * c.α by
    have := c.α_pos; positivity)).trans c.slack
  unfold ρ at *
  linarith

end Rates

variable {ι κ : Type*} [Fintype ι]

def eval (a u : ι → ℝ) : ℝ := ∑ i, a i * u i

theorem eval_diff (a u v : ι → ℝ) (x : ℝ) :
    eval a (fun i => u i - x * v i) = eval a u - x * eval a v := by
  simp only [eval, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem remove (a b u : ι → ℝ) (x : ℝ) :
    eval (fun i => a i - x * b i) u = eval a u - x * eval b u := by
  simp only [eval, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem bound {a u H : ι → ℝ} {A r : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, |u i| ≤ A * (H i + r)) :
    |eval a u| ≤ A * (eval a H + r * ∑ i, a i) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, a i * (A * (H i + r)) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (ha i)]
      exact mul_le_mul_of_nonneg_left (hu i) (ha i)
    _ = _ := by
      simp only [eval, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring

/-- A positive representation of the two columns. For the common part
it suffices that the chosen rate α be small compared to its weight
times its mean on H. -/
structure Step (c : Rates) (H J : ι → ℝ) (H' J' : κ → ℝ) where
  K : κ → ι → ℝ
  ν : ι → ℝ
  pos : ∀ j i, 0 ≤ K j i
  prob : ∀ i, 0 ≤ ν i
  mass : ∑ i, ν i = 1
  gain : c.r ≤ eval ν H
  push : ∀ j, eval (K j) H = H' j
  test : ∀ j, eval (K j) J = J' j
  drift : ∀ j, ∑ i, K j i ≤ c.B * H' j + 1/4
  minor : ∀ j, c.δ ≤ H' j → ∀ i, c.α * ν i ≤ eval ν H * K j i

variable {c : Rates} {H J : ι → ℝ} {H' J' : κ → ℝ}

namespace Step

variable (S : Step c H J H' J') {x A : ℝ}

def offset (x : ℝ) := eval S.ν (fun i => J i - x * H i) / eval S.ν H
def next (x : ℝ) := x + c.α * S.offset x

theorem offset_bound (hA : 0 ≤ A) (h : ∀ i, |J i - x * H i| ≤ A * (H i + c.r)) :
    |S.offset x| ≤ 2 * A := by
  have hs := c.r_pos.trans_le S.gain
  rw [offset, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have h1 := bound S.prob h
  rw [S.mass, mul_one] at h1
  exact h1.trans (by linarith [mul_le_mul_of_nonneg_left S.gain hA])

theorem move (hA : 0 ≤ A) (h : ∀ i, |J i - x * H i| ≤ A * (H i + c.r)) :
    |x - S.next x| ≤ 2 * c.α * A := by
  rw [next, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos c.α_pos]
  exact (mul_le_mul_of_nonneg_left (S.offset_bound hA h) c.α_pos.le).trans_eq (by ring)

theorem contract (hA : 0 ≤ A) (h : ∀ i, |J i - x * H i| ≤ A * (H i + c.r))
    (j : κ) (hj : 0 ≤ H' j) (hone : H' j ≤ 1) :
    |J' j - S.next x * H' j| ≤ (A * c.ρ) * (H' j + c.r) := by
  let u := fun i => J i - x * H i
  have hu : eval (S.K j) u = J' j - x * H' j := by
    rw [show u = (fun i => J i - x * H i) from rfl, eval_diff, S.push, S.test]
  rcases le_total (H' j) c.δ with hsmall | hlarge
  · have hv := bound (S.pos j) (show ∀ i, |u i| ≤ A * (H i + c.r) from h)
    rw [hu, S.push] at hv
    have he := S.move hA h
    calc
      _ = |(J' j - x * H' j) + (x - S.next x) * H' j| := by ring_nf
      _ ≤ |J' j - x * H' j| + |(x - S.next x) * H' j| := abs_add_le _ _
      _ ≤ A * (H' j + c.r * (c.B * H' j + 1/4)) + 2 * c.α * A * H' j := by
        rw [abs_mul, abs_of_nonneg hj]
        exact add_le_add (hv.trans (mul_le_mul_of_nonneg_left
          (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (S.drift j) c.r_pos.le)) hA))
          (mul_le_mul_of_nonneg_right he hj)
      _ = A * (H' j + c.r * (c.B * H' j + 1/4) + 2 * c.α * H' j) := by ring
      _ ≤ _ := by rw [mul_assoc A c.ρ]; exact mul_le_mul_of_nonneg_left (c.low hj hsmall) hA
  · let t := c.α * H' j / eval S.ν H
    have hs := c.r_pos.trans_le S.gain
    have ht : 0 ≤ t := div_nonneg (mul_nonneg c.α_pos.le hj) hs.le
    have hts : t * eval S.ν H = c.α * H' j := div_mul_cancel₀ _ hs.ne'
    let b := fun i => S.K j i - t * S.ν i
    have hpos : ∀ i, 0 ≤ b i := by
      intro i
      apply sub_nonneg.mpr
      rw [← mul_le_mul_iff_right₀ hs, ← mul_assoc, mul_comm (eval S.ν H) t, hts]
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
        c.α_pos.le hone) (S.prob i)) (S.minor j hlarge i)
    have hmass : ∑ i, b i ≤ c.B * H' j + 1 / 4 :=
      le_trans (sum_le_sum fun i _ => sub_le_self _ (mul_nonneg ht (S.prob i))) (S.drift j)
    have hH : eval b H = (1 - c.α) * H' j := by
      dsimp only [b]
      rw [remove, S.push, hts]
      ring
    have hJ : eval b u = J' j - S.next x * H' j := by
      dsimp only [b]
      rw [remove, hu]
      unfold next offset t u
      ring
    rw [← hJ]
    refine (bound hpos (show ∀ i, |u i| ≤ A * (H i + c.r) from h)).trans ?_
    rw [hH, mul_assoc A]
    exact mul_le_mul_of_nonneg_left ((add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hmass c.r_pos.le)).trans (c.high hj)) hA

end Step

/-- A column at each of a sequence of scales, with its own set of
ordered pairs. The reference has unit maximum at the extreme pair. -/
structure Scales (c : Rates) (I : ℕ → Type*) [∀ n, Fintype (I n)] where
  H : ∀ n, I n → ℝ
  J : ∀ n, I n → ℝ
  range : ∀ n i, H n i ∈ Set.Icc (0 : ℝ) 1
  extreme : ∀ n, I n
  one : ∀ n, H n (extreme n) = 1
  kernel : ∀ n, Step c (H n) (J n) (H (n + 1)) (J (n + 1))

namespace Scales

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] (S : Scales c I)

def center : ℕ → ℝ
  | 0 => 0
  | n + 1 => (S.kernel n).next (center n)

variable {A : ℝ}

theorem error (hA : 0 ≤ A) (h : ∀ i, |S.J 0 i| ≤ A * (S.H 0 i + c.r))
    (n : ℕ) (i : I n) :
    |S.J n i - S.center n * S.H n i| ≤ (A * c.ρ ^ n) * (S.H n i + c.r) := by
  induction n with
  | zero => simpa [center] using h i
  | succ n ih =>
    have hp := mul_nonneg hA (pow_nonneg c.rate_pos.le n)
    rw [center, pow_succ, ← mul_assoc A]
    exact (S.kernel n).contract hp ih i (S.range (n+1) i).1 (S.range (n+1) i).2

theorem movement (hA : 0 ≤ A) (h : ∀ i, |S.J 0 i| ≤ A * (S.H 0 i + c.r))
    (n : ℕ) :
    dist (S.center n) (S.center (n+1)) ≤ (2 * c.α * A) * c.ρ ^ n := by
  rw [Real.dist_eq, center, mul_assoc (2 * c.α)]
  exact (S.kernel n).move (mul_nonneg hA (pow_nonneg c.rate_pos.le _)) (S.error hA h n)

/-- A response to every boundary change is determined by one number.
Its value can be read just on the sequence of extreme changes. -/
theorem calibration (hA : 0 ≤ A) (h : ∀ i, |S.J 0 i| ≤ A * (S.H 0 i + c.r)) :
    ∃ x : ℝ, |x| ≤ 4 * A ∧
      Tendsto (fun n => S.J n (S.extreme n)) atTop (𝓝 x) ∧
      ∀ n i, |S.J n i - x * S.H n i| ≤ ((5 + c.r) * A) * c.ρ ^ n := by
  have hm := S.movement hA h
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ c.rate_lt hm)
  have ht (n : ℕ) : |S.center n - x| ≤ 4 * A * c.ρ ^ n := by
    have hd := dist_le_of_le_geometric_of_tendsto _ _ c.rate_lt hm hx n
    rw [Real.dist_eq] at hd
    refine hd.trans_eq ?_
    have hα := c.α_pos
    rw [show (1 - c.ρ) = c.α / 2 by unfold Rates.ρ; ring]
    field_simp
    ring
  have herr (n : ℕ) (i : I n) :
      |S.J n i - x * S.H n i| ≤ ((5 + c.r) * A) * c.ρ ^ n := by
    have hi := S.range n i
    calc
      _ = |(S.J n i - S.center n * S.H n i) + (S.center n - x) * S.H n i| := by ring_nf
      _ ≤ |S.J n i - S.center n * S.H n i| + |(S.center n - x) * S.H n i| := abs_add_le _ _
      _ ≤ A * c.ρ ^ n * (1 + c.r) + 4 * A * c.ρ ^ n := by
        rw [abs_mul, abs_of_nonneg hi.1]
        exact add_le_add ((S.error hA h n i).trans (mul_le_mul_of_nonneg_left
          (add_le_add_left hi.2 _) (mul_nonneg hA (pow_nonneg c.rate_pos.le n))))
          ((mul_le_of_le_one_right (abs_nonneg _) hi.2).trans (ht n))
      _ = _ := by ring
  refine ⟨x, by simpa [center] using ht 0, ?_, herr⟩
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one c.rate_pos.le c.rate_lt).const_mul
    ((5 + c.r) * A)
  rw [mul_zero] at h0
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by simpa [Real.dist_eq, S.one] using herr n (S.extreme n)) h0

end Scales

/-- Keeping identical answers in two ordered disclosures and assigning
all remaining weight to a third ordered difference. -/
theorem same_answer {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (u₀ u₁ v₀ v₁ : ℝ) :
    0 ≤ 1-a ∧ 0 ≤ a ∧ 0 ≤ b-a ∧
    (b * u₁ + (1-b) * u₀) - (a * v₁ + (1-a) * v₀) =
      a * (u₁-v₁) + (1-a) * (u₀-v₀) + (b-a) * (u₁-u₀) := by
  exact ⟨sub_nonneg.mpr (hab.trans hb), ha, sub_nonneg.mpr hab, by ring⟩

end Quench.Boundary
