import Kpz.Profile.WaveSquareLattice
import Kpz.Profile.WaveSquareMoment
import Kpz.Profile.WaveSquareLoop

/-!
# Rank widths and cancellation of the two drifts
-/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n l r : ℕ} {A B : Operator n} {U V : Group n}

open Disk

variable {a : ℂ} {t : ℝ}

theorem physical_grid (ht : 0 ≤ t) (hm : 10^18*(ranks t a:ℝ)^2 ≤ n) :
    Lattice n (ranks t a) (n/(ranks t a:ℝ)) := by
  have hs := scale_at ht hm
  have hp : 0 < (ranks t a:ℝ) := by exact_mod_cast hs.blocks
  exact ⟨hs.blocks,le_trans (by norm_num) hs.width,mul_div_cancel₀ _ hp.ne'⟩

theorem dimensions {m k : ℕ} {w : ℝ} (s : RankScale m k w) (P : Lattice n m w) :
    1 < n := by
  have hn := P.exact_size
  have ht : 1 ≤ (m:ℝ) := by exact_mod_cast s.blocks
  have he := le_mul_of_one_le_left P.nonneg ht
  exact_mod_cast (show 1 < (n:ℝ) by linarith only [P.wide,hn,he])

theorem clock_bounds {w : ℝ} (ht : 0 ≤ t) (P : Lattice n (ranks t a) w) :
    16*w*t*(near 1 a).im^2 ≤ n ∧ 16*w*t*(far 1 a).im^2 ≤ n ∧
    |t*(near 1 a).im^2 - t*(far 1 a).im^2| = Square.drift t a := by
  have hb : 16 * (1 + (past t a + future t a)) * w ≤ n :=
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) P.nonneg).trans_eq P.exact_size
  have he : (near 1 a).im^2 = a.im^2 := by simp [near]
  have hf : (far 1 a).im^2 = a⁻¹.im^2 := by simp [far]
  rw [he,hf]
  unfold past future at hb
  have hw := P.nonneg
  exact ⟨by linarith only [hb,hw,show 0 ≤ w*t*a⁻¹.im^2 by positivity],
    by linarith only [hb,hw,show 0 ≤ w*t*a.im^2 by positivity],rfl⟩

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
