module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Lower bounds on a zero frequency weight

A test is a finite signed combination of times. If the quadratic
form with kernel C(t-s) bounds the square of the total mass from
below, the same lower bound persists under pointwise limits.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Average

open Filter
open scoped Topology

inductive Test where
  | nil
  | add (prev : Test) (a t : ℝ)

namespace Test

def mass : Test → ℝ
  | .nil => 0
  | .add w a _ => w.mass + a

def scale (x : ℝ) : Test → Test
  | .nil => .nil
  | .add w a t => .add (w.scale x) (x*a) t

/-- The convolution of C with the signed combination of point masses. -/
def signal : Test → (ℝ → ℝ) → ℝ → ℝ
  | .nil, _, _ => 0
  | .add w a t, C, u => w.signal C u + a * C (u - t)

/-- For an even kernel this is the associated quadratic form. -/
def energy : Test → (ℝ → ℝ) → ℝ
  | .nil, _ => 0
  | .add w a t, C => w.energy C + 2 * a * w.signal C t + a^2 * C 0

theorem scaled (w : Test) (x : ℝ) (C : ℝ → ℝ) :
    (w.scale x).mass = x * w.mass ∧
    (∀ u, (w.scale x).signal C u = x * w.signal C u) ∧
    (w.scale x).energy C = x^2 * w.energy C := by
  induction w with
  | nil => simp [scale, mass, signal, energy]
  | add w a t ih =>
    simp only [scale, mass, signal, energy, ih.1, ih.2.1, ih.2.2]
    exact ⟨by ring, fun _ => by ring, by ring⟩

theorem tendsto {F : ℕ → ℝ → ℝ} {C : ℝ → ℝ}
    (h : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (C t))) (w : Test) :
    (∀ t, Tendsto (fun n => w.signal (F n) t) atTop (𝓝 (w.signal C t))) ∧
    Tendsto (fun n => w.energy (F n)) atTop (𝓝 (w.energy C)) := by
  induction w with
  | nil => exact ⟨fun _ => tendsto_const_nhds, tendsto_const_nhds⟩
  | add w a t ih =>
    exact ⟨fun u => (ih.1 u).add ((h (u-t)).const_mul a),
      (ih.2.add ((ih.1 t).const_mul (2*a))).add ((h 0).const_mul (a^2))⟩

end Test

def Lower (C : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ w : Test, d * w.mass^2 ≤ w.energy C

theorem Lower.of_tendsto {F : ℕ → ℝ → ℝ} {C : ℝ → ℝ} {d : ℝ}
    (h : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (C t)))
    (hd : ∀ᶠ n in atTop, Lower (F n) d) : Lower C d := by
  intro w
  exact ge_of_tendsto (Test.tendsto h w).2 (hd.mono fun _ hn => hn w)

def values (C : ℝ → ℝ) := {e | ∃ w : Test, w.mass = 1 ∧ w.energy C = e}

lemma values_nonempty (C : ℝ → ℝ) : (values C).Nonempty :=
  ⟨_, .add .nil 1 0, by simp [Test.mass], rfl⟩

/-- Infimum of the quadratic forms of the normalized tests. -/
def weight (C : ℝ → ℝ) := sInf (values C)

variable {C : ℝ → ℝ} {d ε : ℝ}

lemma Lower.le_weight (hd : Lower C d) : d ≤ weight C := by
  refine le_csInf (values_nonempty C) ?_
  rintro _ ⟨w,hw,rfl⟩
  simpa only [hw, one_pow, mul_one] using hd w

lemma Lower.weight (hd : Lower C d) : Lower C (Average.weight C) := by
  have hb : BddBelow (values C) := by
    refine ⟨d, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    simpa only [hw, one_pow, mul_one] using hd w
  intro w
  by_cases h : w.mass = 0
  · simpa [h] using hd w
  have hs := w.scaled w.mass⁻¹ C
  have h1 : (w.scale w.mass⁻¹).mass = 1 := hs.1.trans (inv_mul_cancel₀ h)
  have he := csInf_le hb (show _ ∈ values C from ⟨_, h1, rfl⟩)
  rw [hs.2.2, inv_pow, inv_mul_eq_div] at he
  exact (le_div_iff₀ (sq_pos_of_ne_zero h)).mp he

theorem almost_constant (hd : Lower C d) (h0 : 0 ≤ d) (hC : C 0 ≤ 1)
    (he : 0 < ε) :
    ∃ w : Test, w.mass = 1 ∧ ∀ t, |w.signal C t - weight C| ≤ ε := by
  obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := exists_lt_of_csInf_lt (values_nonempty C)
    (show sInf (values C) < weight C + ε^2 from lt_add_of_pos_right _ (sq_pos_of_pos he))
  refine ⟨w, hw, fun t => ?_⟩
  have hp := hd.weight (w.add ε t)
  have hm := hd.weight (w.add (-ε) t)
  simp only [Test.mass, hw, Test.energy] at hp hm
  have hq := mul_le_mul_of_nonneg_left ((sub_le_self (C 0)
    (h0.trans hd.le_weight)).trans hC) (sq_nonneg ε)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ he
    linarith
  · apply le_of_mul_le_mul_left _ he
    linarith

end Mbl.Sun.Average
