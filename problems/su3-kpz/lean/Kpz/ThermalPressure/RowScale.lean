import Kpz.ThermalPressure.RowWindow

/-!
# Uniform separation of the leading and subleading powers in the thermal drift
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

variable {P W X Y : Family d} {r p q : ℕ} {J : ℂ} {A : ℝ}

def price (A : ℝ) (J : ℂ) (i : RowIndex d) := A * (1+‖J‖*width i)

lemma price_nonneg (hA : 0 ≤ A) (J : ℂ) (i : RowIndex d) :
    0 ≤ price A J i := by
  have := width_pos i
  unfold price
  positivity

def TwoScale (p q : ℕ) (J : ℂ) (W : Family d) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ i (x : ℝ),
    ‖W i x‖ ≤ price A J i * width i ^ p / scale i x ^ q

lemma combine (hA : 0 ≤ A) {B : ℝ} (hB : 0 ≤ B) {a b : ℂ}
    (ha : ‖a - J*b‖ ≤ A * width i ^ p / scale i z ^ q)
    (hb : ‖b‖ ≤ B * width i ^ (p+1) / scale i z ^ q) :
    ‖a‖ ≤ price (A+B) J i * width i ^ p / scale i z ^ q := by
  have hw := width_pos i
  have hs := zero_lt_one.trans_le (scale_one i z)
  have hh := (norm_add_le (a - J*b) (J*b))
  rw [sub_add_cancel,norm_mul] at hh
  refine hh.trans ((add_le_add ha (mul_le_mul_of_nonneg_left hb (norm_nonneg _))).trans ?_)
  rw [←mul_div_assoc,←add_div,pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold price
  linear_combination B * (pow_nonneg hw.le p) + (A * ‖J‖ * width i) * (pow_nonneg hw.le p)

lemma of_axis (h : AxisBound p q (W - J • Y)) (g : AxisBound (p+1) q Y) :
    TwoScale p q J W := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := g
  exact ⟨A+B,by positivity,fun i x => combine hA hB (ha i x) (hb i x)⟩

lemma of_remote (h : Growth p q (X - J • Y)) (g : Growth (p+1) q Y)
    (hs : SmoothAxis W) (he : AtAxis fun i u => X i u = W i u) :
    TwoScale p q J W := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := g
  obtain ⟨R,_,hR⟩ := Remote.and ha (Remote.and hb he)
  obtain ⟨D,hD⟩ := hs.compact q R
  refine ⟨max (A+B) D,le_max_of_le_left (by positivity),fun i x => ?_⟩
  have hu := zero_lt_one.trans_le (scale_one i x)
  have hw := width_pos i
  by_cases hr : R ≤ scale i x
  · obtain ⟨ha,hb,hx⟩ := hR i x (by simpa using hr)
    rw [← hx x rfl]
    refine (combine (J:=J) (a:=X i x) hA hB ha hb).trans ?_
    unfold price
    gcongr
    exact le_max_left _ _
  rw [le_div_iff₀ (by positivity)]
  apply (hD i x (lt_of_not_ge hr)).trans
  have hc : 0 ≤ max (A+B) D := le_max_of_le_left (by positivity)
  exact ((le_max_right (A+B) D).trans (le_mul_of_one_le_right hc
    (le_add_of_nonneg_right (mul_nonneg (norm_nonneg J) hw.le)))).trans
    (le_mul_of_one_le_right (price_nonneg hc J i) (one_le_pow₀ (width_one i)))

lemma TwoScale.smul (h : TwoScale p q J W) (c : ℂ) : TwoScale p q J (c • W) := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨‖c‖*A,by positivity,fun i x => ?_⟩
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_left (ha i x) (norm_nonneg _)).trans_eq ?_
  unfold price
  ring

/-- The shifted second difference is taken separately on the analytic
remainder and the reference Green kernel. Thus its estimate keeps the
actual coefficient of the latter, even when it is arbitrarily small. -/
theorem two_drift (h : WeightLaw P W r J) :
    TwoScale 1 (6+r) J (greenDrift P (species W r)) := by
  obtain ⟨Y,he,hY,hr⟩ := h.expansion
  obtain ⟨X,hx,ha,hb⟩ := h.balance
  have ht := (hY.jet_analytic r).identity hx
    (((he.derivatives r).and ha).mono fun i u hh => hh.1.trans hh.2.symm)
  let G := species (greenFamily (d:=d)) r
  have hg : Growth 2 (4+r) G := Growth.from_tail fun a => green_bound a r
  have hg' : Hol G := (green_hol _).jet_analytic _
  have hr' : Growth 1 (4+r) (X - J • G) :=
    ((hr.differentiate hY (green_hol _) r).size.relax (by omega) (by omega)).congr
      (ht.mono fun i z e => congrArg (· - J * G i z) e)
  have hz := hr'.central (hx.sub (hg'.smul J))
  have hi : rim (X - J • G) - (2:ℂ) • (X - J • G) =
      (rim X - (2:ℂ) • X) - J • (rim G - (2:ℂ) • G) := by
    funext i z
    simp only [rim,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [hi] at hz
  rw [show 6+r = 4+r+2 by omega]
  exact of_remote hz (hg.central hg') (h.regular.drift (h.smooth.jet r)) hb

end RowSum

end Kpz.ThermalPressure
