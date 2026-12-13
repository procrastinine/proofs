import Kpz.Profile.WaveSegmentBlock

/-!
# Independent replacements on one sample space

Three independent unit-time edges describe the original increment and
its two replacements. The other pieces of the rectangle are shared.
-/

noncomputable section

open MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement

open Square Square.Disk Square.Disk.Table

abbrev Bank (n : ℕ) := Edge n × Trial n

abbrev bankLaw (n : ℕ) [NeZero n] (u y l : ℝ) :=
  (axisLaw n 1).prod (trialLaw n 1 u y l)

variable {n : ℕ}

def fresh (j : Bool) (p : Bank n) := if j then p.2.1 else p.1

def base (r : ℝ) (p : Bank n) : Draw n := (stretch r p.2.2.1,p.2.2.2)

def redo (r : ℝ) (j : Bool) (p : Bank n) : Draw n := (stretch r (fresh j p),p.2.2.2)

def swapIn (r : ℝ) (p : Bank n) : Trial n := (stretch r p.1,redo r true p)

theorem bank_base (n : ℕ) [NeZero n] {r : ℝ} (_hr : 0 < r) (u y l : ℝ) :
    MeasurePreserving (base r) (bankLaw n u y l) (drawLaw n (r^2) u y l) := by
  have hp : MeasurePreserving (fun p : Bank n => p.2.2)
      (bankLaw n u y l) (drawLaw n 1 u y l) := measurePreserving_snd.comp measurePreserving_snd
  exact ((axis_scale n r).prod (MeasurePreserving.id (spanLaw n u y l))).comp hp

theorem bank_link (n : ℕ) [NeZero n] {r : ℝ} (_hr : 0 < r) (u y l : ℝ) (j : Bool) :
    MeasurePreserving (fun p => (fresh j p, base r p)) (bankLaw n u y l)
      ((axisLaw n 1).prod (drawLaw n (r^2) u y l)) := by
  have hs := (axis_scale n r).prod (MeasurePreserving.id (spanLaw n u y l))
  have hp := (MeasurePreserving.id (axisLaw n 1)).prod hs
  cases j
  · exact (MeasurePreserving.id (axisLaw n 1)).prod (hs.comp measurePreserving_snd)
  · exact hp.comp measurePreserving_snd

theorem bank_swap (n : ℕ) [NeZero n] {r : ℝ} (_hr : 0 < r) (u y l : ℝ) :
    MeasurePreserving (swapIn r) (bankLaw n u y l) (trialLaw n (r^2) u y l) := by
  have hs : MeasurePreserving Prod.snd (drawLaw n 1 u y l) (spanLaw n u y l) :=
    measurePreserving_snd
  exact (axis_scale n r).prod ((axis_scale n r).prod hs)

theorem bank_redo (n : ℕ) [NeZero n] {r : ℝ} (hr : 0 < r) (u y l : ℝ) (j : Bool) :
    MeasurePreserving (redo r j) (bankLaw n u y l) (drawLaw n (r^2) u y l) := by
  have hp := (trial_link j).comp (bank_swap n hr u y l)
  cases j <;> exact hp

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement
