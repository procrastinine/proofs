import Kpz.Profile.WaveUniformRowBudget
import Kpz.Profile.WaveUniformGridEstimate
import Kpz.Profile.WaveUniformClockLimit

/-!
# Bounds from the three physical scales of a cell

The real and imaginary changes of a factor are controlled by
the radius and the width. The remaining input to the cell is
a distance between two spatial phases, at a time determined by
the cell length.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {R : ℝ} {s : ι → RowLabel}
  {L : List ι} {i : ι}

variable {δ a t h H b u q l : ℝ} {w : ℂ}

structure Leg (n : ℕ) (s : ι → RowLabel) (L : List ι) (a t δ : ℝ) : Prop where
  span : duration n s L = t
  width : ∀ i ∈ L, (s i).r ≤ δ
  speed : ∀ i ∈ L, |(s i).v-a| ≤ δ

omit [NeZero n] [Fintype ι] in
lemma Leg.bounds (hL : Leg n s L a t δ) (hd : δ ≤ H) (ha : |a| ≤ H)
    (i : ι) (hi : i ∈ L) :
    (s i).r ≤ 2*H ∧ |(s i).v| ≤ 2*H := by
  constructor
  · linarith only [hL.width i hi,hd,ha,abs_nonneg a]
  linarith only [hL.speed i hi,hd,ha,abs_sub_abs_le_abs_sub (s i).v a]

omit [Fintype ι] in
theorem Leg.ordinary (hL : Leg n s L a t δ) (hs : ∀ i, Small R (s i))
    (hr : 0 < R) (hw : ‖w‖ = 1) (hn : 1 < n) (j : Fin n)
    (hH : 6*R*(2*H) ≤ 1) (hd : δ ≤ H) (ha : |a| ≤ H)
    (hm : 64*δ^2*R^2*n*((n:ℝ)+1) ≤ 1) :
    logVariance hs w j L ≤ 16*R^2/n*t ∧ moveSum hs w L/n ≤ 288*R^2*t := by
  rw [← hL.span]
  refine ⟨variance_sum_le hs hr hw hn j hH L (fun i hi => ?_),motion_cost hs hr hw.le L⟩
  obtain ⟨h₁,h₂⟩ := hL.bounds hd ha i hi
  refine ⟨h₁,h₂,le_trans ?_ hm⟩
  have hp := (s i).positive
  gcongr
  exact hL.width i hi

omit [Fintype ι] in
theorem Leg.frozen (hL : Leg n s L a t δ) (hs : ∀ i, Small R (s i))
    (hr : 0 < R) (hw : ‖w‖ = 1)
    (hh : 6*R*(2*h) ≤ 1) (ht : h^2 ≤ t) (hd : δ ≤ h) (ha : |a| ≤ h)
    (hm : δ^2*n*((n:ℝ)+1) ≤ t) :
    pathCost hs w (response R 0 w).re n (288*R^2*t) L ≤ 3000*R^4*t/n*t := by
  refine frozen_sum_le hs hr hw n hh ht L hL.span (fun i hi => ?_)
  obtain ⟨h₁,h₂⟩ := hL.bounds hd ha i hi
  refine ⟨h₁,h₂,le_trans ?_ hm⟩
  have hp := (s i).positive
  gcongr
  exact hL.width i hi

lemma cell_total {d x y c J : ℝ} (hd : 1 ≤ d) (hr : 0 < R) (ht : 0 < t)
    (hu : 0 ≤ u) (hl : 1 ≤ l) (hc : |c| ≤ R)
    (hx : x ≤ 3000*R^4*t/d*t) (hy : y ≤ 3000*R^4*t/d*t)
    (hj : J ≤ 20000*t*u*l^2) (hR : R^2*t ≤ 2*b) (hb : u ≤ b)
    (hq : 6000*b*l^2 ≤ q^2) :
    3*(x + y + c^2*((d-1)/d^2*J)) ≤ 16*R^2/d*t*q^2 := by
  have hp : 0 < d := by linarith
  have he := hu.trans hb
  let Z := R^2/d*t
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hi : 3000*R^4*t/d*t ≤ 6000*Z*(b*l^2) := by
    have h₁ : R^2*t ≤ 2*(b*l^2) := hR.trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right he (one_le_pow₀ hl)) (by norm_num))
    unfold Z
    have hz := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ R^2/d*t)
    simp only [div_eq_mul_inv] at hz ⊢
    linarith only [hz]
  have hk : c^2*((d-1)/d^2*J) ≤ 20000*Z*(b*l^2) := by
    have hs := pow_le_pow_left₀ (abs_nonneg c) hc 2
    rw [sq_abs] at hs
    have ht' : (d-1)/d^2 ≤ 1/d := by
      field_simp
      linarith
    calc
      _ ≤ c^2*((d-1)/d^2*(20000*t*u*l^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj
          (div_nonneg (sub_nonneg.mpr hd) (sq_nonneg _))) (sq_nonneg _)
      _ ≤ R^2*(1/d*(20000*t*b*l^2)) := by
        have : 0 ≤ d-1 := sub_nonneg.mpr hd
        gcongr
      _ = _ := by unfold Z; ring
  change _ ≤ 16*R^2/d*t*q^2
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (hx.trans hi) (hy.trans hi)) hk) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  have hg := mul_le_mul_of_nonneg_left hq hz
  unfold Z at hg ⊢
  simp only [div_eq_mul_inv] at hg ⊢
  linarith only [hg]

lemma close_cell {x y : ℝ} (hx : |x-y| ≤ δ+δ) (hy : y^2 ≤ 16384*t*u*l^2)
    (hδ : δ^2 ≤ t*u*l^2) (ht : 0 < t) (hu : 0 ≤ u) : x^2 ≤ 20000*t*u*l^2 := by
  have hh : (x-y)^2 ≤ (δ+δ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  linarith only [hh,hδ,hy,sq_nonneg ((x-y)-y/16),show 0 ≤ t*u*l^2 by positivity]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
