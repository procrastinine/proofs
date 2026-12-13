module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Choosing the interval for a given observation time

Two neighboring successful lengths may have an arbitrarily large ratio. It suffices
that their logarithms have ratio tending to one. Estimates valid eventually on
the successful lengths then give estimates at all sufficiently large times.
-/

@[expose] public section
noncomputable section

namespace Mbl.Front

open Filter Real
open scoped Topology

variable {R : ℕ → ℝ} {a b p : ℝ}

/-- The only comparison of successive lengths used here is the one on logarithms. -/
structure Scales (R : ℕ → ℝ) : Prop where
  grows : Tendsto R atTop atTop
  ratio : Tendsto (fun j => log (R (j+1)) / log (R j)) atTop (𝓝 1)

lemma Scales.step (h : Scales R) (ha : 1 < a) :
    ∀ᶠ j in atTop, R (j+1) ≤ (R j)^a := by
  filter_upwards [h.ratio.eventually_lt_const ha, h.grows.eventually (eventually_gt_atTop 1),
      (h.grows.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop 0)]
    with j hj hr hs
  have hr₀ : 0 < R j := by linarith
  change 0 < R (j+1) at hs
  refine (log_le_log_iff hs (rpow_pos_of_pos hr₀ _)).mp ?_
  rw [log_rpow hr₀]
  exact ((div_lt_iff₀ (log_pos hr)).mp hj).le

/-- A constant prefactor can be absorbed in any increase of a power. -/
lemma power_margin (hab : a < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ b := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (eventually_ge_atTop C)]
    with x hx hc
  calc
    _ ≤ x ^ (b-a) * x ^ a := mul_le_mul_of_nonneg_right hc (rpow_nonneg hx.le _)
    _ = x ^ b := by rw [← rpow_add hx, sub_add_cancel]

lemma Scales.next_small (h : Scales R) (hp : 0 < p) (hp' : p < 1)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ j in atTop, C * R (j+1) ≤ (R j) ^ (1 / p) := by
  obtain ⟨d, hd, hd'⟩ := exists_between
    (show (1 : ℝ) < 1 / p from (lt_div_iff₀ hp).mpr (by simpa using hp'))
  filter_upwards [h.step hd, h.grows.eventually (power_margin hd' C)] with j hs ht
  exact (mul_le_mul_of_nonneg_left hs hC).trans ht

/-- Bracket a real length by two consecutive terms past a chosen starting index. -/
lemma bracket (h : Tendsto R atTop atTop) (m : ℕ) {y : ℝ} (hy : R m ≤ y) :
    ∃ j ≥ m, R j ≤ y ∧ y < R (j+1) := by
  classical
  have hex : ∃ j : ℕ, m ≤ j ∧ y < R j :=
    ((eventually_ge_atTop m).and (h.eventually (eventually_gt_atTop y))).exists
  obtain ⟨hm,hn⟩ := Nat.find_spec hex
  have hgt : m < Nat.find hex := hm.lt_of_ne (by
    intro he
    rw [← he] at hn
    exact (not_lt_of_ge hy) hn)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find hex ≠ 0 by omega)
  rw [hj] at hgt hn
  have hmj : m ≤ j := by omega
  refine ⟨j,hmj,le_of_not_gt ?_,hn⟩
  intro hg
  exact Nat.find_min hex (m := j) (by omega) ⟨hmj,hg⟩

/-- Any eventually valid interval estimate can be used inside this power window. -/
theorem Scales.select (h : Scales R) {P : ℕ → Prop} (hP : ∀ᶠ j in atTop, P j)
    (ha : 0 < a) (hab : a < b) :
    ∀ᶠ u : ℝ in atTop, ∃ j, P j ∧ u^a < R j ∧ R j ≤ u^b ∧ u^b < R (j+1) := by
  have he : 1 < b/a := (lt_div_iff₀ ha).mpr (by simpa using hab)
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((hP.and (h.step he)).and
    (h.grows.eventually (eventually_gt_atTop 0)))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (ha.trans hab)).eventually (eventually_ge_atTop (R m))]
    with u hu hmu
  obtain ⟨j,hj,hj₁,hj₂⟩ := bracket h.grows m hmu
  obtain ⟨⟨hp,hs⟩,hr⟩ := hm j hj
  refine ⟨j, hp, lt_of_not_ge ?_, hj₁, hj₂⟩
  intro hn
  have hle := Real.rpow_le_rpow hr.le hn (show 0 ≤ b/a from by linarith)
  rw [← rpow_mul hu.le, mul_div_cancel₀ _ ha.ne'] at hle
  exact hj₂.not_ge (hs.trans hle)

end Mbl.Front
