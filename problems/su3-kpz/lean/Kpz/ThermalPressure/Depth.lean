import Kpz.ThermalPressure.Labels

/-!
# Principal size and error uniformly over the spectral labels
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.ThermalState.Fusion

variable {J I : Type*} [Fintype I] {C : Coordinates J I}
    {k m D : ℕ} {i : RowIndex k} {w : ℂ}

lemma sum_depth {f : I → ℕ → ℂ} {j : J} {B : ℝ} (hp : Depth C i D) (hb : 0 ≤ B)
    (h : ∀ a, ∀ n ∈ Finset.range (C.pos j a), ‖f a n‖ ≤ B) :
    ‖∑ a, ∑ n ∈ Finset.range (C.pos j a), f a n‖ ≤ D * B := by
  have h₁ (a : I) : ‖∑ n ∈ Finset.range (C.pos j a), f a n‖ ≤ C.pos j a * B := by
    apply (norm_sum_le ..).trans
    simpa using (Finset.sum_le_sum (h a))
  refine ((norm_sum_le ..).trans (Finset.sum_le_sum fun a _ => h₁ a)).trans ?_
  rw [←Finset.sum_mul,←Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.length j) hb

lemma Depth.central (hp : Depth C i D) (h : Phases C) (j : J) :
    ‖((offsetValue C - C.value j:ℝ):ℂ)‖ ≤ D * ((1+(D:ℝ)) * width i) := by
  have hv := width_pos i
  rw [←gap_total h j,Complex.ofReal_sum]
  simp only [Complex.ofReal_sum,Complex.ofReal_intCast]
  exact sum_depth hp (by positivity) fun a n hn => (hp.close h j a hn).upper

lemma cone_denom (i : RowIndex k) (hz : cone i.2 w) :
    scale i w ^ 2 ≤ 8 * ‖quadratic i w‖ := by
  have hr : (quadratic i w).re = w.re^2 - w.im^2 +
      (width i + height i.1)^2 / 4 := by
    rw [quadratic,← Complex.ofReal_natCast,← Complex.ofReal_add,
      ← Complex.ofReal_pow, Complex.add_re]
    simp [sq,Complex.mul_re]
  have he := (le_abs_self _).trans (Complex.abs_re_le_norm (quadratic i w))
  rw [hr] at he
  change 8*|w.im| ≤ scale i w at hz
  have hh := pow_le_pow_left₀ (by positivity) hz 2
  rw [mul_pow,sq_abs] at hh
  have hp := width_pos i
  unfold scale at hh ⊢
  nlinarith [sq_abs w.re,sq_nonneg (width i - 2*|w.re|),
    show 0 ≤ width i * height i.1 by positivity]

lemma Depth.main (hp : Depth C i D) (h : Phases C) (j : J) (hw : cone i.2 w) :
    ‖((offsetValue C - C.value j:ℝ):ℂ) / quadratic i w‖ ≤
    (8*D*(1+(D:ℝ))) * magnitude i w := by
  have hx := zero_lt_one.trans_le (scale_one i w)
  have hv := width_pos i
  have he : (scale i w)^2 / 8 ≤ ‖quadratic i w‖ := by linarith [cone_denom i hw]
  rw [norm_div]
  refine (div_le_div₀ (by positivity) (hp.central h j) (by positivity) he).trans_eq ?_
  unfold magnitude
  ring

def jetCoeff (C : Coordinates J I) (w : ℂ) (l : ℕ) (j : J) :=
  (-1:ℂ)^l * (Complex.I * iteratedDeriv l (phaseSum C j) w)

def chiefCoeff (C : Coordinates J I) (i : RowIndex k) (w : ℂ) (l : ℕ) (j : J) :=
  if l = 0 then Complex.I * (((offsetValue C - C.value j:ℝ):ℂ) / quadratic i w) else 0

lemma Depth.chief (hp : Depth C i D) (h : Phases C) (j : J) (hw : cone i.2 w)
    (l : ℕ) : ‖chiefCoeff C i w l j‖ ≤ (8*D*(1+(D:ℝ))) * magnitude i w := by
  rw [chiefCoeff]
  split
  · rw [norm_mul,Complex.norm_I,one_mul]
    exact hp.main h j hw
  · rw [norm_zero]
    have := magnitude_pos i w
    positivity

theorem uniform_jetCoeff (k m D : ℕ) :
    ∃ B L : ℝ, 0 ≤ B ∧ ∀ {J I : Type} [Fintype I] {C : Coordinates J I}
      {i : RowIndex k} (_ : Depth C i D) (_ : Phases C) (j : J) (l : Fin m)
      (w : ℂ), cone i.2 w → L ≤ scale i w →
      ‖jetCoeff C w l.val j - chiefCoeff C i w l.val j‖ ≤
        B * ((scale i w)⁻¹ * magnitude i w) := by
  obtain ⟨B,L,hB,he⟩ := uniform_loss k m D
  refine ⟨D*B,max L (2*(D:ℝ)),by positivity,?_⟩
  intro J I hi C i hp h j l w hw hs
  have hh : jetCoeff C w l.val j - chiefCoeff C i w l.val j =
      (-1:ℂ)^l.val * (Complex.I *
        ∑ a, ∑ n ∈ Finset.range (C.pos j a), loss i (gapIndex C a n) l.val w) := by
    rw [jetCoeff,chiefCoeff,←sum_loss h j (hp.free h hw ((le_max_right _ _).trans hs))]
    by_cases hl : l.val = 0
    · simp [hl,mul_sub]
    · simp [hl]
  rw [hh,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_mul,Complex.norm_I,
    one_mul,mul_assoc]
  have ht := magnitude_pos i w
  have hv := zero_lt_one.trans_le (scale_one i w)
  exact sum_depth hp (by positivity) fun a n hn => he _ _ (hp.close h j a hn) l w hw ((le_max_left _ _).trans hs)

end Kpz.ThermalPressure
