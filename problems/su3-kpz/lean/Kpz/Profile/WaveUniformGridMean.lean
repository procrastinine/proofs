import Kpz.Profile.WaveUniformGridLaw
import Kpz.Profile.WaveUniformDriftMean
import Kpz.Profile.WaveUniformSizeStep

/-!
# Expected logarithms along the finite grid

The one-line expansion is quadratic in the width. Summing its
remainder costs one mesh factor times the duration of the path,
independently of its number of lines.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n} {s : Fin m → RowLabel} {L M : List (Fin m)}
  {δ ε a b h t u R q l : ℝ}


def rankSlope (j : Fin n) : ℝ := ((n:ℝ)-2*j.val-1) / n

omit [NeZero n] in
lemma rankSlope_le (j : Fin n) : |rankSlope j| ≤ 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  rw [rankSlope,abs_div,abs_of_pos hn,div_le_iff₀ hn,abs_le]
  constructor <;> linarith only [hj,Nat.cast_nonneg (α := ℝ) j.val]

def meanConstant (n R : ℝ) := (108*(n+1)+30)*R^3

private lemma mean_one (hn : 1 < n) (j : Fin n) {r y C : ℝ} (hr : 0 < R)
    (hw : 0 < r) (hd : r ≤ δ) (hy : |y| ≤ 3*r*R)
    (he : |y^2-r^2*C| ≤ 30*R^3*δ*r^2) :
    |siteMean y j - rankSlope j*C*(r^2/((n:ℝ)+1))| ≤
      meanConstant n R * δ * (r^2/((n:ℝ)+1)) := by
  have hp : 0 < (n:ℝ) := by positivity
  have ha := (siteMean_quadratic hn j y).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 3) (by norm_num))
  have hh : |rankDrift y j-rankSlope j*C*(r^2/((n:ℝ)+1))| ≤
      30*R^3*δ*r^2/((n:ℝ)+1) := by
    have h₁ : rankDrift y j-rankSlope j*C*(r^2/((n:ℝ)+1)) =
        rankSlope j * (y^2-r^2*C)/((n:ℝ)+1) := by
      rw [rankDrift,clock,rankSlope]
      field_simp
    rw [h₁,abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ) < n+1)]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (rankSlope_le _)).trans he) (by positivity)
  refine (abs_sub_le _ (rankDrift y j) _).trans ((add_le_add ha hh).trans ?_)
  have h₂ : 4*(3*r*R)^3 ≤ 108*R^3*δ*r^2 := by
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ R^3*r^2 by positivity)]
  refine (add_le_add_left h₂ _).trans_eq ?_
  unfold meanConstant
  field_simp

omit [NeZero n] in
lemma sum_difference {f : Fin m → ℝ} {C E : ℝ} (n : ℕ)
    (he : ∀ i ∈ L, |f i-C*((s i).r^2/((n:ℝ)+1))| ≤ E*((s i).r^2/((n:ℝ)+1))) :
    |(L.map f).sum-C*duration n s L| ≤ E*duration n s L := by
  induction L with
  | nil => simp [duration]
  | cons i L ih =>
    change |f i+(L.map f).sum-C*((s i).r^2/((n:ℝ)+1)+duration n s L)| ≤
      E*((s i).r^2/((n:ℝ)+1)+duration n s L)
    rw [mul_add,mul_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (he i (by simp)) (ih fun k hk =>
      he k (List.mem_cons_of_mem _ hk)))

theorem Leg.drift (hL : Leg n s L a t δ) (hs : ∀ i, Small R (s i))
    (hr : 0 < R) (hn : 1 < n) (j : Fin n) (ha : |a*R| ≤ 1/4) (θ : ℝ) :
    |logMean hs (-Arc.arc θ) j L - rankSlope j * clockDensity R θ a * t| ≤
      meanConstant n R * δ * t := by
  rw [← hL.span,logMean]
  apply sum_difference
  intro i hi
  have hw : ‖-Arc.arc θ‖ = 1 := by rw [norm_neg,Arc.arc_norm]
  exact mean_one hn j hr (s i).positive (hL.width i hi) (argument_bound hr (hs i) hw)
    (argument_square hr (hs i) ha (hL.width i hi) (hL.speed i hi) θ)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
