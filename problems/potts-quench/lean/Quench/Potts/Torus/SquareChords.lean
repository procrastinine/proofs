module

public import Quench.Potts.Torus.SquareVacuum

/-!
# Spatial momentum suppression by the square transfer

The finite speed inequality bounds the chord of the momentum in
terms of the Hamiltonian gap. Near the top of the square spectrum
one may replace the gap by the loss of the transfer eigenvalue.
This avoids logarithms at zero eigenvalues.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Real Cubic

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n t : ℕ} {l : ℝ} {P : Bulk l} (D : Calibrated C P)

def phase (L : RowLine C (finRotate n)) :=
  L.value ((shift (finRotate n).symm).map Complex.ofReal)

def chord (L : RowLine C (finRotate n)) := ‖1 - phase L‖

def chordBound := 6 + 2 * bound 0 + 2 / radius 0

theorem chordBound_pos : 0 < chordBound := by
  have := bound_pos 0
  have := radius_pos 0
  unfold chordBound
  positivity

variable (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C)

theorem phase_norm : ‖phase L‖ = 1 := L.physical_shift_norm

omit [Nonempty C] in
theorem chord_nonneg : 0 ≤ chord L := norm_nonneg _

theorem chord_le : chord L ≤ 2 := by
  exact (norm_sub_le (1:ℂ) (phase L)).trans_eq (by rw [norm_one,phase_norm];norm_num)

theorem absorb_loss {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (t : ℕ) :
    (t:ℝ) * a^t * (1-a) ≤ 1 := by
  have hi (k : ℕ) : (k:ℝ) * a^k * (1-a) ≤ 1-a^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := mul_le_mul_of_nonneg_left ih ha
      have h₂ := mul_le_mul_of_nonneg_right
        (show a^(k+1) ≤ 1 from pow_le_one₀ ha hu) (sub_nonneg.mpr hu)
      rw [pow_succ,Nat.cast_succ]
      rw [pow_succ] at h₂
      linarith
  exact (hi t).trans (sub_le_self _ (pow_nonneg ha _))

include D

theorem chord_gap (hn : 0 < n) :
    chord L ≤ L.gap Ω l + 2 * (1/(n:ℝ)) := by
  have he := L.speed_momentum Ω hn D.count D.ang D.acute
  rw [← L.physical_shift_exp, mul_comm,← le_div_iff₀ (velocity_pos D.ang D.acute),
    sub_le_iff_le_add] at he
  refine he.trans (add_le_add le_rfl ?_)
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right
    ((penalty_le D.count).trans (by norm_num)) (Nat.cast_nonneg _)

theorem chord_loss (hn : 0 < n) :
    chord L ≤ chordBound * (1/(n:ℝ) + (1-L.square Ω l)) := by
  let x := 1/(n:ℝ) + (1-L.square Ω l)
  have h₁ := L.square_le_one Ω D.ang D.acute
  have h₂ : 1/(n:ℝ) ≤ x := le_add_of_nonneg_right (sub_nonneg.mpr h₁)
  have h₃ : 1-L.square Ω l ≤ x := le_add_of_nonneg_left (by positivity)
  have hx : 0 ≤ x := (by positivity : 0 ≤ 1/(n:ℝ)).trans h₂
  have hb := bound_pos 0
  have hr := radius_pos 0
  have hc : 6 + 2 * bound 0 ≤ chordBound := le_add_of_nonneg_right (by positivity)
  change chord L ≤ chordBound * x
  rcases le_or_gt x (radius 0) with h|h
  · rcases le_or_gt x (1/2) with he|he
    · obtain ⟨hp,hs⟩ := D.dispersion L Ω hn h₂ h (Or.inr h₃)
      have hl : L.distance Ω l ≤ 2*(1-L.square Ω l) := by
        have ht := log_le_sub_one_of_pos (inv_pos.mpr hp)
        rw [log_inv,← one_div,div_sub_one hp.ne',le_div_iff₀ hp] at ht
        rw [RowLine.distance]
        apply (mul_le_mul_iff_left₀ hp).mp
        nlinarith [sub_nonneg.mpr h₁]
      have hcub : x^3 ≤ x := pow_le_of_le_one hx (by linarith) (by decide)
      refine (chord_gap D L Ω hn).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right hc hx))
      linarith [(abs_le.mp hs).1,mul_le_mul_of_nonneg_left hcub hb.le]
    refine (chord_le L).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc hx))
    nlinarith
  have hu : 2 / radius 0 ≤ chordBound := le_add_of_nonneg_left (by positivity)
  refine (chord_le L).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu hx))
  exact (div_mul_cancel₀ 2 hr.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left h.le (by positivity))

theorem chord_damped (hn : 0 < n) (ht : t ≤ n) :
    (t:ℝ) * L.square Ω l ^ t * chord L ≤ 2 * chordBound := by
  have hp := L.square_nonneg Ω l
  have hu := L.square_le_one Ω D.ang D.acute
  have hc := chordBound_pos
  have he : (t:ℝ) * L.square Ω l ^ t * (1/n) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hp hu)).trans
      (Nat.cast_le.mpr ht)
  refine (mul_le_mul_of_nonneg_left (chord_loss D L Ω hn) (by positivity :
    0 ≤ (t:ℝ) * L.square Ω l ^ t)).trans ?_
  rw [mul_left_comm, mul_add]
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add he (absorb_loss hp hu t)) hc.le) (by ring_nf;exact le_rfl)

end Quench.Potts.SpinTorus
