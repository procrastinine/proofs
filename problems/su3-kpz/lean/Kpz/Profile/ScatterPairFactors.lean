import Kpz.Profile.ScatterShiftMoment

/-!
# Equal-rapidity factors

For two pairs at the same rapidity the four exchanges reduce to a
conjugation of two independent outer moves. The middle conjugation
of the charge is exactly the shifted second charge on registers
two and three.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter.RectangleModule

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d) {w z : ℝ}

def outerMove (w : ℝ) :=
  front ι (R.stripMatrix ha₀ ha (-(w:ℂ))) * back ι (R.stripMatrix ha₀ ha (w:ℂ))

def middleMove (z : ℝ) := middle ι (R.stripMatrix ha₀ ha (z:ℂ))

lemma middleMove_inverse (hz : |z| < 1) :
    R.middleMove ha₀ ha (-z) * R.middleMove ha₀ ha z = 1 := by
  rw [middleMove,middleMove,Complex.ofReal_neg,← map_mul,
    R.strip_inverse ha₀ ha (t := (z:ℂ)) hz,map_one]

lemma outerMove_inverse (hw : |w| < 1) :
    R.outerMove ha₀ ha (-w) * R.outerMove ha₀ ha w = 1 := by
  have he := R.strip_inverse ha₀ ha (t := (w:ℂ)) hw
  rw [outerMove,outerMove,Complex.ofReal_neg,neg_neg,Matrix.mul_assoc,
    ← Matrix.mul_assoc (back _ _),← aux_site_comm,Matrix.mul_assoc (front _ _),
    ← map_mul (back ι),he,map_one,Matrix.mul_one,← map_mul,mul_eq_one_comm.mp he,map_one]

lemma outerMove_commute (hw : |w| < 1) (q : Mat (Fin d)) :
    Commute (R.outerMove ha₀ ha w) (back ι (R.pairCharge q)) := by
  unfold outerMove
  exact (show Commute (front ι (R.stripMatrix ha₀ ha (-(w:ℂ)))) (back ι (R.pairCharge q)) from aux_site_comm _ _).mul_left
    ((R.strip_charge ha₀ ha (z := (w:ℂ)) hw q).map (back ι))

lemma crossing_factors (u x y : ℝ) :
    R.crossing ha₀ ha u u x y =
      R.middleMove ha₀ ha ((x+y)/2) * R.outerMove ha₀ ha ((y-x)/2) *
        R.middleMove ha₀ ha (-((x+y)/2)) := by
  have h₁ : upper u x - lower u y = (((x+y)/2:ℝ):ℂ) := by
    rw [upper,lower]; push_cast; ring
  have h₂ : upper u x - upper u y = -(((y-x)/2:ℝ):ℂ) := by
    rw [upper,upper]; push_cast; ring
  have h₃ : lower u x - lower u y = (((y-x)/2:ℝ):ℂ) := by
    rw [lower,lower]; push_cast; ring
  have h₄ : lower u x - upper u y = ((-((x+y)/2):ℝ):ℂ) := by
    rw [lower,upper]; push_cast; ring
  rw [crossing,Braid.cross,h₁,h₂,h₃,h₄,middleMove,middleMove,outerMove]
  simp only [move₁,move₂,move₃,Matrix.mul_assoc]

lemma middleMove_conjugate (hz : |z| < 1) (q : Mat (Fin d)) :
    R.middleMove ha₀ ha (-z) * back ι (R.pairCharge q) * R.middleMove ha₀ ha z =
      back ι (R.pairCharge q) + middle ι (R.shiftCharge ha₀ ha q z) := by
  let A := R.action q
  have hc : Commute (R.middleMove ha₀ ha z) (back ι (siteHom ι ι A)) := by
    rw [← fourth_slot]
    exact middle_outside _ _
  have he : R.middleMove ha₀ ha (-z) * back ι (siteHom ι ι A) * R.middleMove ha₀ ha z =
      back ι (siteHom ι ι A) := by
    rw [Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc,R.middleMove_inverse ha₀ ha hz,Matrix.one_mul]
  rw [pairCharge,map_add,Matrix.mul_add,Matrix.add_mul,he,shiftCharge,map_sub,
    map_mul,map_mul,third_slot]
  simp only [middleMove,Complex.ofReal_neg]
  abel

end Kpz.Profile.Scatter.RectangleModule
