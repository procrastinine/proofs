module

public import Monitored.Summation
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Packing influences along a row

The weight at a fresh point is the largest contribution from
an earlier selected bond. The near part has bounded total mass,
and for the far part we sum its square before summing over the row.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

variable {E : Type*}

abbrev Kernel (E : Type*) := ℕ → E → E → ℝ

def exposure (k : Kernel E) : ℕ → Pattern E → E → ℝ
  | _, [], _ => 0
  | h, none::l, y => exposure k (h+1) l y
  | h, some (x,z)::l, y => max (max (k h x y) (k h z y)) (exposure k (h+1) l y)

def tally (a : ℕ → ℝ) : ℕ → Pattern E → ℝ
  | _, [] => 0
  | h, none::l => tally a (h+1) l
  | h, some _::l => a h + tally a (h+1) l

theorem exposure_nonneg (k : Kernel E) (h : ℕ) (l : Pattern E) (y : E) :
    0 ≤ exposure k h l y := by
  induction l generalizing h with
  | nil => exact le_rfl
  | cons c l ih =>
    rcases c with _ | ⟨x,z⟩
    · exact ih _
    · rw [exposure]
      exact (ih _).trans (le_max_right _ _)

theorem exposure_add {k u v : Kernel E} (hk : ∀ h x y, k h x y ≤ u h x y + v h x y)
    (h : ℕ) (l : Pattern E) (y : E) :
    exposure k h l y ≤ exposure u h l y + exposure v h l y := by
  induction l generalizing h with
  | nil => simp [exposure]
  | cons c l ih =>
    rcases c with _ | ⟨x,z⟩
    · exact ih _
    · simp only [exposure]
      refine max_le (max_le ?_ ?_) ((ih _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      · exact (hk _ _ _).trans (add_le_add
          ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_left _ _).trans (le_max_left _ _)))
      · exact (hk _ _ _).trans (add_le_add
          ((le_max_right _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_left _ _)))

theorem tally_bound {a : ℕ → ℝ} (ha : ∀ h, 0 ≤ a h) (h : ℕ) (l : Pattern E) :
    tally a h l ≤ ∑ i ∈ Ico h (h+l.length), a i := by
  induction l generalizing h with
  | nil => simp [tally]
  | cons c l ih =>
    have he : Ico h (h+(c::l).length) = insert h (Ico (h+1) (h+1+l.length)) := by
      ext j
      simp
      omega
    rw [he, sum_insert (by simp)]
    cases c with
    | none => exact (ih _).trans (le_add_of_nonneg_left (ha _))
    | some p => exact add_le_add le_rfl (ih _)

theorem tally_debit (a : ℕ → ℝ) (h : ℕ) (l : Pattern E) :
    tally a (h+1) l = debit (fun i j => a (j-i)) (h+l.length) l := by
  induction l generalizing h with
  | nil => rfl
  | cons c l ih =>
    have he : h + (c::l).length = h+1+l.length := by simp; omega
    cases c <;> simp only [tally, debit, he, ih, Nat.add_sub_cancel]

theorem tally_linear (a b : ℕ → ℝ) (c d : ℝ) (h : ℕ) (l : Pattern E) :
    tally (fun j => c * a j + d * b j) h l =
      c * tally a h l + d * tally b h l := by
  induction l generalizing h with
  | nil => simp [tally]
  | cons p l ih => cases p <;> simp only [tally, ih]; ring

variable [DecidableEq E] {s : Finset E}

theorem exposure_pow {k : Kernel E} {a : ℕ → ℝ} (n : ℕ) (hn : n ≠ 0)
    (hk : ∀ h x y, 0 ≤ k h x y)
    (ha : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ^ n ≤ a h)
    (h : ℕ) {i : ℕ} {l : Pattern E} (hl : l ∈ patterns s i) :
    ∑ y ∈ s, exposure k h l y ^ n ≤ 2 * tally a h l := by
  induction i generalizing h l with
  | zero =>
    simp [patterns] at hl
    simp [hl, exposure, tally, hn]
  | succ i ih =>
    obtain ⟨p,hp,l,hl',rfl⟩ := (mem_iff_cons s i l).mp hl
    rcases p with _ | ⟨x,z⟩
    · exact ih (h+1) (l := l) hl'
    · obtain ⟨hx,hz,_⟩ := (pair_mem x z).mp hp
      calc
        _ ≤ ∑ y ∈ s, (k h x y ^ n + k h z y ^ n + exposure k (h+1) l y ^ n) := by
          refine sum_le_sum fun y _ => ?_
          have h₁ := hk h x y
          have h₂ := hk h z y
          have h₃ := exposure_nonneg k (h+1) l y
          rw [exposure]
          rcases max_choice (max (k h x y) (k h z y)) (exposure k (h+1) l y) with hm | hm
          · rw [hm]
            rcases max_choice (k h x y) (k h z y) with ht | ht
            · rw [ht]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
            · rw [ht]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
          · rw [hm]
            exact le_add_of_nonneg_left (by positivity)
        _ ≤ _ := by
          rw [sum_add_distrib, sum_add_distrib, tally]
          linarith only [ha h x hx, ha h z hz, ih (h+1) hl']

theorem exposure_mass {k : Kernel E} {a : ℕ → ℝ}
    (hk : ∀ h x y, 0 ≤ k h x y)
    (ha : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ≤ a h)
    (h : ℕ) {i : ℕ} {l : Pattern E} (hl : l ∈ patterns s i) :
    ∑ y ∈ s, exposure k h l y ≤ 2 * tally a h l := by
  simpa using exposure_pow (a := a) 1 (by decide) hk
    (fun j x hx => by simpa using ha j x hx) h hl

def closeRows (k : Kernel E) (r : ℕ) : Kernel E :=
  fun h x y => if h ≤ r then k h x y else 0

def farRows (k : Kernel E) (r : ℕ) : Kernel E :=
  fun h x y => if r < h then k h x y else 0

def headCost (a : ℕ → ℝ) (r : ℕ) := 2 * ∑ h ∈ range (r+1), a h

def tailCost (b : ℕ → ℝ) (r : ℕ) (h : ℕ) := if r < h then b h else 0

theorem close_mass {k : Kernel E} {a : ℕ → ℝ} (r : ℕ)
    (hk : ∀ h x y, 0 ≤ k h x y)
    (ha : ∀ h, 0 ≤ a h) (hA : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ≤ a h)
    {i : ℕ} {l : Pattern E} (hl : l ∈ patterns s i) :
    ∑ y ∈ s, exposure (closeRows k r) 1 l y ≤ headCost a r := by
  let c (h : ℕ) := if h ≤ r then a h else 0
  have hc (h : ℕ) : 0 ≤ c h := by simp only [c]; split <;> simp [ha]
  apply (exposure_mass (k := closeRows k r) (a := c)
    (fun h x y => by simp only [closeRows]; split <;> simp [hk])
    (fun h x hx => by
      by_cases hr : h ≤ r
      · simpa [c,closeRows,hr] using hA h x hx
      · simp [c,closeRows,hr]) 1 hl).trans
  unfold headCost
  gcongr
  apply (tally_bound hc 1 l).trans
  rw [show (∑ h ∈ Ico 1 (1+l.length), c h) =
      ∑ h ∈ (Ico 1 (1+l.length)).filter (fun x => x ≤ r), a h by rw [sum_filter]]
  exact sum_le_sum_of_subset_of_nonneg (by intro x hx; simp at hx ⊢; omega) (fun x _ _ => ha x)

omit [DecidableEq E] in
theorem close_le {k : Kernel E} (r h : ℕ) (l : Pattern E) (y : E) :
    exposure (closeRows k r) h l y ≤ exposure k h l y := by
  induction l generalizing h with
  | nil => exact le_rfl
  | cons c l ih =>
    rcases c with _ | ⟨x,z⟩
    · exact ih _
    · simp only [exposure]
      by_cases hr : h ≤ r
      · simpa only [closeRows, hr, ↓reduceIte] using
          max_le_max (le_refl (max (k h x y) (k h z y))) (ih (h+1))
      · simp only [closeRows, hr, ↓reduceIte, max_self]
        exact (max_le (exposure_nonneg k (h+1) l y) (ih _)).trans (le_max_right _ _)

theorem far_square {k : Kernel E} {b : ℕ → ℝ} (r : ℕ)
    (hk : ∀ h x y, 0 ≤ k h x y)
    (hB : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ^ 2 ≤ b h)
    {i : ℕ} {l : Pattern E} (hl : l ∈ patterns s i) :
    (∑ y ∈ s, exposure (farRows k r) 1 l y) ^ 2 ≤
        s.card * (2 * tally (tailCost b r) 1 l) := by
  apply sq_sum_le_card_mul_sum_sq.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine exposure_pow 2 (by decide) ?_ ?_ 1 hl
  · intro h x y
    simp only [farRows]
    split <;> simp [hk]
  · intro h x hx
    by_cases hr : r < h
    · simpa [farRows, tailCost, hr] using hB h x hx
    · simp [farRows, tailCost, hr]

def profile (k : Kernel E) (u : ℝ) (l : Pattern E) (y : E) :=
  u + exposure k 1 l y

def rowCost (s : Finset E) (u J : ℝ) := 3 * (s.card * u) ^ 2 + J * (s.card * u)

def charge (s : Finset E) (a b : ℕ → ℝ) (r : ℕ) (J : ℝ) (h : ℕ) :=
  (2 * J + 6 * headCost a r) * a h + 6 * s.card * tailCost b r h

/-- Quadratic and linear contributions from the marked sites of a pattern.
The bound is additive in the active rows and independent of the bonds chosen. -/
theorem packing {k : Kernel E} {a b : ℕ → ℝ} {u J : ℝ} (r : ℕ)
    (hk : ∀ h x y, 0 ≤ k h x y)
    (ha : ∀ h, 0 ≤ a h) (hA : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ≤ a h)
    (hB : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ^ 2 ≤ b h)
    (hu : 0 ≤ u) (hJ : 0 ≤ J)
    {i : ℕ} {l : Pattern E} (hl : l ∈ patterns s i) :
    let B := ∑ y ∈ s, profile k u l y
    B * (B + J) ≤ rowCost s u J + tally (charge s a b r J) 1 l := by
  let F := ∑ y ∈ s, exposure (farRows k r) 1 l y
  let M := ∑ y ∈ s, exposure (closeRows k r) 1 l y
  let V := ∑ y ∈ s, exposure k 1 l y
  let R : ℝ := s.card * u
  have hV : 0 ≤ V := sum_nonneg fun _ _ => exposure_nonneg _ _ _ _
  have hM : 0 ≤ M := sum_nonneg fun _ _ => exposure_nonneg _ _ _ _
  have hMV : M ≤ V := sum_le_sum fun y _ => close_le _ _ _ _
  have hVM : V ≤ M + F := by
    unfold V M F
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => exposure_add ?_ _ _ _
    intro h x y
    rcases le_or_gt h r with h₁ | h₁
    · simp [closeRows, farRows, h₁, not_lt.mpr h₁]
    · simp [closeRows, farRows, h₁, not_le.mpr h₁]
  have hVR : (R + V)^2 ≤ 3 * R^2 + 3 * M^2 + 3 * F^2 := by
    have hR : 0 ≤ R := by unfold R; positivity
    calc
      _ ≤ (R + (M + F))^2 := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg (R-M), sq_nonneg (R-F), sq_nonneg (M-F)]
  have hM₂ : M^2 ≤ headCost a r * (2 * tally a 1 l) := by
    rw [sq]
    exact mul_le_mul (close_mass r hk ha hA hl)
      (hMV.trans (exposure_mass hk hA 1 hl)) hM (hM.trans (close_mass r hk ha hA hl))
  have hF₂ : F^2 ≤ s.card * (2 * tally (tailCost b r) 1 l) := far_square r hk hB hl
  have he : ∑ y ∈ s, profile k u l y = R + V := by simp [profile, sum_add_distrib, R, V]
  have ht := tally_linear a (tailCost b r) (2*J + 6 * headCost a r) (6*s.card) 1 l
  change tally (charge s a b r J) 1 l = _ at ht
  dsimp only
  rw [he, rowCost, ht]
  change (R + V) * (R + V + J) ≤ 3 * R ^ 2 + J * R + _
  linarith only [hVR, hM₂, hF₂, mul_le_mul_of_nonneg_left
    (show V ≤ 2 * tally a 1 l from exposure_mass hk hA 1 hl) hJ]

end Monitored.Row
