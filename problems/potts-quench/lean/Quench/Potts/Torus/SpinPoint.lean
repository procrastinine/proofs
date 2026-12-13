module

public import Quench.Potts.Torus.SpinIteration

/-!
# A pointwise estimate on a periodic rectangle

The iteration needs only block moments at the same width and times
between one half and one times the original period. After using both
orientations one obtains a power bound in the larger circular
displacement. The aspect ratio enters through a single truncation.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Real RowSpectrum

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n m N t s j : ℕ} {l u U R : ℝ} {P : Bulk l}

def span (i : Fin m) := min i.val (m-i.val)

def truncation (n : ℕ) (i : Fin m) := min (span i) (min n (m/4))

def smoothing := ⌈phaseScale⌉₊

theorem smoothing_pos : 0 < smoothing := Nat.ceil_pos.mpr phaseScale_pos

theorem span_le (i : Fin m) : 2*span i ≤ m := by unfold span; omega

theorem truncation_size (i : Fin m) (hR : 4 ≤ R) (h : (m:ℝ) ≤ R * n) :
    (↑(span i + 1 : ℕ):ℝ) ≤ R * (truncation n i+1:ℕ) := by
  have he : truncation n i = span i ∨ truncation n i = n ∨ truncation n i = m/4 := by
    unfold truncation
    omega
  rcases he with e|e|e <;> rw [e]
  · exact le_mul_of_one_le_left (by positivity) (by linarith)
  · have ht : (↑(span i+1 : ℕ):ℝ) ≤ m :=
      Nat.cast_le.mpr (by unfold span; omega)
    exact ht.trans (h.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_succ _)) (by linarith)))
  · have ht : (↑(span i+1 : ℕ):ℝ) ≤ 4 * (m/4+1:ℕ) := by
      exact_mod_cast (show span i+1 ≤ 4*(m/4+1) by unfold span;omega)
    exact ht.trans (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _))

variable [NeZero n] (D : Calibrated C P)
include D

theorem axis_truncate (f : C → ℝ) (i : Fin m) (ht : t ≤ span i) :
    axis P f n i.val (m-i.val) ≤ axis P f n t (m-2*t+t) := by
  unfold span at ht
  rcases le_total i.val (m-i.val) with h|h
  · rw [show m-2*t+t = m-i.val+(i.val-t) by omega]
    exact axis_mono D f (by omega) h
  rw [axis_swap,show m-2*t+t = i.val+(m-i.val-t) by omega]
  exact axis_mono D f (by omega) h

variable [NeZero m]

def pointFactor (R u : ℝ) := 2 * (4 * (smoothing:ℝ)) ^ u * R ^ u

theorem time_bound (f : C → ℝ) (i : Fin m) (p : Fin n) (hR : 4 ≤ R)
    (hm : (m:ℝ) ≤ R*n) (hu : 0 ≤ u) (hu' : u ≤ 2) (hU : 0 ≤ U)
    (h : ∀ r : ℕ, m ≤ 2*r → r ≤ m → ∀ k : ℕ, 0 < k → k ≤ n → k ≤ r →
        moment P f n r k ≤ U * ((N:ℝ)/k)^u) :
    |point (scale P) (bond l) f i p| ≤
      pointFactor R u * U * ((N:ℝ)/(span i+1:ℕ))^u := by
  let t := truncation n i
  have hm' := NeZero.pos m
  have ht : t ≤ n ∧ t ≤ span i ∧ 4*t ≤ m := by unfold t truncation;omega
  refine (point_axis D f i p).trans ((axis_truncate D f i ht.2.1).trans ?_)
  have h₁ := axis_control (N := N) D f smoothing_pos (Nat.le_ceil _)
    hu hu' hU ht.1 (s := m-2*t) (fun a ha k hk hkn hka =>
      h _ (by omega) (by omega) k hk hkn (by omega))
  refine h₁.trans ?_
  have h₂ := size_change N (show 0 < t+1 by omega) (by linarith : 0 ≤ R)
    (truncation_size i hR hm) hu
  rw [pointFactor]
  calc
    _ ≤ 2 * ((4*(smoothing:ℝ))^u * U * (R^u * ((N:ℝ)/(span i+1:ℕ))^u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by norm_num)
    _ = _ := by ring

theorem point_bound (f : C → ℝ) (i : Fin m) (p : Fin n) (hR : 4 ≤ R)
    (hm : (m:ℝ) ≤ R*n) (hn : (n:ℝ) ≤ R*m)
    (hu : 0 ≤ u) (hu' : u ≤ 2) (hU : 0 ≤ U)
    (h : ∀ a b : ℕ, min n m ≤ 2 * min a b → max a b ≤ max n m →
      ∀ k : ℕ, 0 < k → k ≤ a → k ≤ b →
        moment P f a b k ≤ U * ((N:ℝ)/k)^u) :
    |point (scale P) (bond l) f i p| ≤
      pointFactor R u * U * ((N:ℝ)/(max (span i) (span p)+1:ℕ))^u := by
  rcases le_total (span i) (span p) with h'|h'
  · rw [max_eq_right h',point_swap]
    exact time_bound D f p i hR hn hu hu' hU fun r hr hr' => h m r (by omega) (by omega)
  rw [max_eq_left h']
  exact time_bound D f i p hR hm hu hu' hU fun r hr hr' => h n r (by omega) (by omega)

end Quench.Potts.SpinTorus
