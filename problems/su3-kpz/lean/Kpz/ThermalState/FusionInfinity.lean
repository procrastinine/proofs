import Kpz.ThermalState.FusionTotal

/-!
# Uniformity at large spectral parameter and width
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- Linear factors of the unshifted denominator. We measure growth
away from both singular points, allowing arbitrary fixed translates. -/
def lineFactor (e : Bool) (n : ℕ) (z : ℂ) :=
  z + (if e then tip else -tip) * ((n:ℂ)+1)

def room (n : ℕ) (z : ℂ) :=
  min ‖lineFactor true n z‖ ‖lineFactor false n z‖

lemma room_le (e : Bool) (n : ℕ) (z : ℂ) : room n z ≤ ‖lineFactor e n z‖ := by
  cases e
  · exact min_le_right _ _
  · exact min_le_left _ _

lemma room_nonneg (n : ℕ) (z : ℂ) : 0 ≤ room n z :=
  le_min (norm_nonneg _) (norm_nonneg _)

lemma lineFactor_move (e : Bool) (n t : ℕ) (z v : ℂ) :
    lineFactor e (n+t) (z+v) = lineFactor e n z + (v + (if e then tip else -tip) * t) := by
  simp only [lineFactor,Nat.cast_add]
  ring

lemma room_move (n t : ℕ) (z v : ℂ) :
    room n z ≤ room (n+t) (z+v) + (‖v‖ + t) := by
  have h (e : Bool) : room n z - (‖v‖+t) ≤ ‖lineFactor e (n+t) (z+v)‖ := by
    let w := v + (if e then tip else -tip)*t
    have hw : ‖w‖ ≤ ‖v‖ + t := by
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      cases e <;> simp [tip] <;> linarith [Nat.cast_nonneg (α := ℝ) t]
    have hs := norm_sub_le (lineFactor e n z + w) w
    rw [add_sub_cancel_right] at hs
    rw [lineFactor_move]
    change _ ≤ ‖lineFactor e n z + w‖
    linarith [room_le e n z]
  exact sub_le_iff_le_add.mp (le_min (h true) (h false))

def Large (P : ℕ → ℂ → Prop) := ∃ R : ℝ, ∀ n z, R ≤ room n z → P n z

namespace Large

variable {P Q : ℕ → ℂ → Prop}

lemma of_forall (h : ∀ n z, P n z) : Large P := ⟨0,fun n z _ => h n z⟩

lemma at_least (t : ℝ) : Large fun n z => t ≤ room n z := ⟨t,fun _ _ => id⟩

lemma mono (h : Large P) (g : ∀ n z, P n z → Q n z) : Large Q := by
  obtain ⟨R,h⟩ := h
  exact ⟨R,fun n z he => g n z (h n z he)⟩

lemma and (h : Large P) (g : Large Q) : Large fun n z => P n z ∧ Q n z := by
  obtain ⟨R,h⟩ := h
  obtain ⟨T,g⟩ := g
  exact ⟨max R T,fun n z he => ⟨h n z (le_trans (le_max_left _ _) he),
    g n z (le_trans (le_max_right _ _) he)⟩⟩

lemma move (h : Large P) (t : ℕ) (v : ℂ) : Large fun n z => P (n+t) (z+v) := by
  obtain ⟨R,h⟩ := h
  refine ⟨R+(‖v‖+t),fun n z he => h _ _ ?_⟩
  linarith [room_move n t z v]

lemma locally (h : Large P) : Large fun n z => ∀ᶠ w in 𝓝 z, P n w := by
  obtain ⟨R,h⟩ := h
  refine ⟨R+1, fun n z he => ?_⟩
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
  rw [Metric.mem_ball,dist_eq_norm] at hw
  apply h
  have hm := room_move n 0 z (w-z)
  rw [Nat.add_zero,add_sub_cancel,Nat.cast_zero,add_zero] at hm
  linarith

end Large

end Kpz.ThermalState.Fusion
