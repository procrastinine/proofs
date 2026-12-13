import Kpz.Profile.WaveSegmentProbe
import Kpz.Profile.WaveSquareRanks

/-!
# The drift allowance for a short segment
-/

noncomputable section

open Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open _root_.Kpz.Profile.UniformColour.Certificate.Angular _root_.Kpz.Profile.UniformColour.Certificate.Angular.RankOne

namespace Portion

variable {n k r l a : ℕ} {U V : Group n} {A : Operator n} {W : Matrix (Fin n) (Fin k) ℂ}


open Square.Disk Square.Disk.Table Angular.RankOne.Rail

variable {m q : ℕ} {t w c : ℝ} {z : ℂ}

lemma fluctuation_cost [NeZero n] (j : Fin n) (ht : 0 ≤ t)
    (hQ : (q:ℝ) ≤ 2*w) (hz : 16*w*t*z.im^2 ≤ n)
    (hc : drift n j.val t z - c ≤ 0.4) :
    exp (-2*q*c) * exp (rate j (2*q) z*t) ≤ exp 2 ^ q := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hw : 4*q*z.im^2*t/n ≤ (0.5:ℝ) := by
    apply (div_le_iff₀ hn).mpr
    linarith only [mul_le_mul_of_nonneg_right hQ (show 0 ≤ t*z.im^2 by positivity),hz]
  rw [← exp_add,← exp_nat_mul,exp_le_exp]
  calc
    _ = 2*(q:ℝ) * (drift n j.val t z - c + 4*q*z.im^2*t/n) := by
      unfold drift rate rankSlope
      ring
    _ ≤ 2*(q:ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

lemma direction_cost (s : RankScale m k w) (hp : (a:ℝ) ≤ 3.01*w) :
    exp 2 ≤ exp 2.3 ^ 2 * ((⌊2*w⌋₊:ℝ)/(exp 1 * ((a:ℝ)+⌊2*w⌋₊))) := by
  have hw := s.width_pos
  let q := ⌊2*w⌋₊
  have hq : 0 < q := by have := s.test_length; have := s.pos; unfold q; omega
  have he : (a:ℝ) + q ≤ exp 1.6 * q := by
    have h : 2.6 ≤ exp 1.6 := by linarith only [Real.add_one_le_exp 1.6]
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) q),
      show 1.99*w ≤ (q:ℝ) from s.test_floor.1,hp]
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by change 0 < exp 1*((a:ℝ)+q); positivity)).mpr
  calc
    _ ≤ exp 2 * (exp 1 * (exp 1.6 * q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (exp_pos _).le) (exp_pos _).le
    _ = _ := by
      rw [← mul_assoc (exp 1),← mul_assoc,← exp_add,← exp_add,pow_two,← exp_add]
      norm_num [q]

lemma bias [NeZero n] (ht : 0 ≤ t) (hz : 16*w*t*z.im^2 ≤ n)
    (hr : r ≤ n) (hw : (r:ℝ)-l ≤ 3.01*w) :
    drift n (n-r) t (conj z) - (-drift n l t z) ≤ 0.4 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [drift,drift,Nat.cast_sub hr,Complex.conj_im]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ t*z.im^2 by positivity),hz,
    show 0 ≤ t*z.im^2 by positivity]

end Portion

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
