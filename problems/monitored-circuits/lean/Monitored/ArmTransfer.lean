module

public import Monitored.Packing

/-!
# Critical schedules from a product estimate for pivotal points

It suffices to bound the joint influence by a product with one factor
per inserted site. Here the row kernel is allowed to vary with the
size of the cylinder.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

variable {E : Type*} {k : Kernel E} {u : ℝ}

/-- Either point can be inserted first. The second can be close
to the first even if none of the earlier rows is nearby. -/
def armWeight (k : Kernel E) (u : ℝ) : Pattern E → ℝ
  | [] => 1
  | none::l => armWeight k u l
  | some (x,y)::l =>
    armWeight k u l * (profile k u l x * (profile k u l y + k 0 x y))

theorem profile_nonneg (hu : 0 ≤ u) (k : Kernel E) (l : Pattern E) (x : E) :
    0 ≤ profile k u l x := add_nonneg hu (exposure_nonneg _ _ _ _)

theorem armWeight_nonneg (hk : ∀ h x y, 0 ≤ k h x y) (hu : 0 ≤ u) (l : Pattern E) :
    0 ≤ armWeight k u l := by
  induction l with
  | nil => simp [armWeight]
  | cons c l ih =>
    rcases c with _ | ⟨x,y⟩
    · exact ih
    · rw [armWeight]
      exact mul_nonneg ih (mul_nonneg (profile_nonneg hu _ _ _)
        (add_nonneg (profile_nonneg hu _ _ _) (hk _ _ _)))

theorem armWeight_empty (k : Kernel E) (u : ℝ) (t : ℕ) :
    armWeight k u (List.replicate t none) = 1 := by
  induction t <;> simp_all [armWeight, List.replicate_succ]

variable [DecidableEq E] {s : Finset E} {a b : ℕ → ℝ}

theorem sum_active (l : Pattern E)
    (hk : ∀ h x y, 0 ≤ k h x y) (hu : 0 ≤ u)
    (hA : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ≤ a h) :
    let B := ∑ y ∈ s, profile k u l y
    ∑ c ∈ picks s, rate s c * armWeight k u (c::l) * exp (extra c) ≤
       armWeight k u l * (1 + (exp 1 / s.card) * (B * (B + a 0))) := by
  intro B
  have hp := armWeight_nonneg hk hu l
  let c := armWeight k u l * (exp 1 / s.card)
  have hc : 0 ≤ c := by unfold c; positivity
  rw [sum_picks]
  simp only [rate, armWeight, extra, exp_zero, one_mul, mul_one]
  calc
    _ ≤ armWeight k u l + ∑ x ∈ s, c * profile k u l x * (B + a 0) := by
      apply add_le_add le_rfl
      refine sum_le_sum fun x hx => ?_
      calc
        _ = c * profile k u l x * ∑ y ∈ s.erase x, (profile k u l y + k 0 x y) := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by unfold c; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc (profile_nonneg hu _ _ _))
          apply (sum_le_sum_of_subset_of_nonneg (erase_subset x s) (fun y _ _ =>
            add_nonneg (profile_nonneg hu _ _ _) (hk _ _ _))).trans
          rw [sum_add_distrib]
          exact add_le_add le_rfl (hA 0 x hx)
    _ = _ := by
      rw [← sum_mul, ← mul_sum]
      unfold c B
      ring

def fee (s : Finset E) (a b : ℕ → ℝ) (r : ℕ) (i j : ℕ) : ℝ :=
  exp 1 / s.card * charge s a b r (a 0) (j-i)

omit [DecidableEq E] in
theorem fee_eq (s : Finset E) (a b : ℕ → ℝ) (r : ℕ) (l : Pattern E) :
    debit (fee s a b r) l.length l =
      exp 1 / s.card * tally (charge s a b r (a 0)) 1 l := by
  have hs (i : ℕ) (p : Pattern E) :
      debit (fee s a b r) i p = exp 1 / s.card *
        debit (fun m j => charge s a b r (a 0) (j-m)) i p := by
    induction p with
    | nil => simp [debit]
    | cons c l ih => cases c <;> simp [debit, ih, fee, mul_add]
  rw [hs]
  congr 1
  simpa using (tally_debit (charge s a b r (a 0)) 0 l).symm

def expense (a b : ℕ → ℝ) (r N t : ℕ) : ℝ :=
  exp 1 * ((2 * a 0 + 6 * headCost a r) * ((∑ i ∈ range t, a i) / N) +
    6 * ∑ i ∈ range t, tailCost b r i)

omit [DecidableEq E] in
theorem fee_total {r t : ℕ} (hs : 0 < s.card) (ha : ∀ h, 0 ≤ a h) (hb : ∀ h, 0 ≤ b h)
    (he : expense a b r s.card t ≤ 1) {i : ℕ} (hi : i < t) :
    ∑ j ∈ Ico (i+1) t, fee s a b r i j ≤ 1 := by
  let c (j : ℕ) := exp 1 / s.card * charge s a b r (a 0) j
  have h₀ : 0 ≤ headCost a r := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ha _)
  have hc (j : ℕ) : 0 ≤ c j := by
    have ht : 0 ≤ tailCost b r j := by unfold tailCost; split <;> simp [hb]
    have h₁ := ha 0
    have h₂ := ha j
    unfold c charge
    positivity
  calc
    _ = ∑ h ∈ Ico 1 (t-i), c h := by
      rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show t-i-1=t-(i+1) by omega]
      apply sum_congr rfl
      intro x _
      change c (i + 1 + x - i) = c (1+x)
      congr 1
      omega
    _ ≤ ∑ h ∈ range t, c h :=
      sum_le_sum_of_subset_of_nonneg (by intro h hh; simp at hh ⊢; omega) (fun h _ _ => hc h)
    _ = expense a b r s.card t := by
      simp only [c, charge, ← mul_sum, sum_add_distrib, expense]
      have hN : (s.card : ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ 1 := he

theorem arm_bounds {r t : ℕ} (hs : 0 < s.card)
    (hk : ∀ h x y, 0 ≤ k h x y) (hu : 0 ≤ u)
    (ha : ∀ h, 0 ≤ a h) (hb : ∀ h, 0 ≤ b h)
    (hA : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ≤ a h)
    (hB : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ^ 2 ≤ b h)
    (he : expense a b r s.card t ≤ 1) :
    Bounds s t (armWeight k u) (fun _ => exp 1 / s.card * rowCost s u (a 0)) (fee s a b r) := by
  refine ⟨armWeight_nonneg hk hu, rfl, armWeight_empty _ _ _,
    fun _ hi => fee_total hs ha hb he hi, ?_⟩
  intro i _ l hl
  apply (sum_active l hk hu hA).trans
  rw [← length_eq hl, fee_eq, add_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (packing r hk ha hA hB hu (ha 0) hl) (by positivity)))
    (armWeight_nonneg hk hu l)

/-- Comparison with independent bonds with the exact same marginals.
The geometric input only concerns the independent law. -/
theorem arm_schedule {r : ℕ} {L : List (Layer s)} (hs : 0 < s.card)
    (hk : ∀ h x y, 0 ≤ k h x y) (hu : 0 ≤ u)
    (ha : ∀ h, 0 ≤ a h) (hb : ∀ h, 0 ≤ b h)
    (hA : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ≤ a h)
    (hB : ∀ h, ∀ x ∈ s, ∑ y ∈ s, k h x y ^ 2 ≤ b h)
    (he : expense a b r s.card L.length ≤ 1)
    {f : Config E → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hJ : ∀ l ∈ patterns s L.length, influence L l f ≤ armWeight k u l) :
    |scheduled L f - product L f| ≤
      exp (L.length * exp 1 * (3 * s.card * u ^ 2 + a 0 * u)) - 1 := by
  apply ((arm_bounds hs hk hu ha hb hA hB he).schedule hf hJ).trans_eq
  simp only [sum_const, card_range, nsmul_eq_mul, rowCost]
  have hn : (s.card : ℝ) ≠ 0 := by positivity
  congr 2
  field_simp

end Monitored.Row
