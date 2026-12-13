module

public import Quench.FK.Profile

/-!
# Comparing signed observables through an oriented measurement

For a measurement F, suppose X plus F and X minus F are both
oriented. Then the change in F is bounded in absolute value by
the change in X. The same comparison applies to both entries of
a connected correlation. In particular the exchange minus the
transverse term controls their sum.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Matrix

variable {J C E : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {L R X Y F G : Matrix (J → C) (J → C) ℝ}

def Controls (X F : Matrix (J → C) (J → C) ℝ) := Oriented (X + F) ∧ Oriented (X - F)

namespace Controls

theorem add {A B : Matrix (J → C) (J → C) ℝ} (h : Controls X F) (g : Controls A B) :
    Controls (X + A) (F + B) := by
  constructor
  · rw [add_add_add_comm]
    exact h.1.add g.1
  · rw [add_sub_add_comm]
    exact h.2.add g.2

theorem smul (h : Controls X F) {d : ℝ} (hd : 0 ≤ d) : Controls (d • X) (d • F) := by
  constructor
  · rw [← smul_add]
    exact Oriented.smul hd h.1
  · rw [← smul_sub]
    exact Oriented.smul hd h.2

theorem energy (p : J × J) (j : J) :
    Controls (spatial C p - transverse C j) (spatial C p + transverse C j) := by
  constructor
  · rw [show spatial C p - transverse C j + (spatial C p + transverse C j) =
        spatial C p + spatial C p by abel]
    exact Oriented.add (.exchange p) (.exchange p)
  · rw [show spatial C p - transverse C j - (spatial C p + transverse C j) =
        -transverse C j + -transverse C j by abel]
    exact Oriented.add (.opposite j) (.opposite j)

theorem bound (h : Associated L R) (hF : Controls X F) (hG : Controls Y G) :
    |covariance L R F G| ≤ covariance L R X Y := by
  have hp := h.positive hF.1 hG.1
  have hm := h.positive hF.2 hG.2
  have hpm := h.positive hF.1 hG.2
  have hmp := h.positive hF.2 hG.1
  have ha (A B D : Matrix (J → C) (J → C) ℝ) :
      covariance L R (A+B) D = covariance L R A D + covariance L R B D := by
    rw [covariance, fluctuation_add_left, add_div, covariance, covariance]
  have hb (A B D : Matrix (J → C) (J → C) ℝ) :
      covariance L R A (B+D) = covariance L R A B + covariance L R A D := by
    rw [covariance, fluctuation_add_right, add_div, covariance, covariance]
  simp only [ha, hb, covariance_sub_left, covariance_sub_right] at hp hm hpm hmp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Controls

namespace Network

variable [Fintype E] [Nonempty C] {A B : Network J E}

omit [Nonempty C] in
theorem inside_add (β u v : ℝ) :
    inside A B β u v (X+F) = inside A B β u v X + inside A B β u v F := by
  rw [inside, expectation, Matrix.mul_add, Matrix.trace_add, add_div]
  rfl

omit [Nonempty C] in
theorem inside_sub (β u v : ℝ) :
    inside A B β u v (X-F) = inside A B β u v X - inside A B β u v F := by
  rw [inside, expectation, Matrix.mul_sub, Matrix.trace_sub, sub_div]
  rfl

theorem inside_control {β u v u' v' : ℝ}
    (h : Oriented (B.H C - A.H C)) (hf : Controls X F)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ u') (hv' : v ≤ v') (ht : u'+v' ≤ β) :
    |inside A B β u' v' F - inside A B β u v F| ≤
      inside A B β u' v' X - inside A B β u v X := by
  have hp := inside_mono h hf.1 hu hv hu' hv' ht
  have hm := inside_mono h hf.2 hu hv hu' hv' ht
  rw [inside_add, inside_add] at hp
  rw [inside_sub, inside_sub] at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Network

end Quench.FK
