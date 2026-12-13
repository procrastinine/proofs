import Kpz.Headline.TraceGreenFlux

/-!
# Summing the defect over the height index

The first derivative costs one inverse width. For the mixed spatial
and temporal comparison, the second-order remainder costs two
inverse widths when the shift is at most one twentieth of the width.
-/

noncomputable section

open Real Filter Set MeasureTheory
namespace Kpz.Headline.Static.Comparison.Green
open Kpz.Profile.Scatter.Cell Kpz.Profile.Cut.Jet

variable {d n : ℕ} {E δ : ℝ} {p : Response d}

private lemma sum_plane {g : Plane d → ℝ} {A : ℝ} (hd : 0 < (d:ℝ))
    (ha : 0 ≤ A) (hg : ∀ a, |g a| ≤ A/d) :
    |∑ a, g a| ≤ A := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun a _ => hg a)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hb : ((d-1:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le _ _
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ A/d)).trans_eq
    (mul_div_cancel₀ _ hd.ne')

def Bound (p : Response d) (n : ℕ) (E : ℝ) :=
  ∀ (a : Plane d) (u : ℝ), |p.defect a n u| ≤ E*((n:ℝ)+1+|u|)^2

variable (hd : 0 < (d:ℝ)) (hs : 100*(d:ℝ) ≤ n+1) (he : 0 ≤ E)
  (hf : Bound p n E)

include hd hs he hf

lemma Bound.zero : |layer p 0 n| ≤ 13*E*((n:ℝ)+1) := by
  refine sum_plane hd (by positivity) fun a => ?_
  exact ((inward_envelope a n hs).zero (by positivity) he (hf a)).trans_eq (by ring)

lemma Bound.one : |layer p 1 n| ≤ 54*E := by
  refine sum_plane hd (by positivity) fun a => ?_
  exact ((inward_envelope a n hs).one (by positivity) he (hf a)).trans_eq (by ring)

lemma Bound.shift (hδ : 0 ≤ δ) (hu : δ ≤ (n:ℝ)+1) :
    |layer (move p δ) 0 n| ≤ 52*E*((n:ℝ)+1) := by
  refine sum_plane hd (by positivity) fun a => ?_
  unfold residual
  simp_rw [move_defect]
  exact ((inward_envelope a n hs).shift (by positivity) he (hf a) hδ hu).trans_eq (by ring)

def difference (p : Response d) (δ : ℝ) (n : ℕ) :=
  layer (move p δ) 0 n - layer p 0 n - δ*layer p 1 n

lemma Bound.near (hδ : 0 ≤ δ) (hu : δ ≤ (n:ℝ)+1) :
    |difference p δ n| ≤ 120*E*((n:ℝ)+1) := by
  unfold difference
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul,abs_of_nonneg hδ]
  linarith only [hf.shift hd hs he hδ hu,hf.zero hd hs he,
    mul_le_mul hu (hf.one hd hs he) (abs_nonneg _) (by positivity),
    mul_nonneg he (by positivity : 0 ≤ (n:ℝ)+1)]

lemma Bound.far (hδ : 0 ≤ δ) (hu : δ ≤ ((n:ℝ)+1)/20) :
    |difference p δ n| ≤ 364*E*δ^2/((n:ℝ)+1) := by
  unfold difference layer
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  refine sum_plane hd (by positivity) fun a => ?_
  rw [residual_remainder]
  exact ((inward_envelope a n hs).approx (by positivity) he (hf a) hδ hu).trans_eq (by ring)

end Kpz.Headline.Static.Comparison.Green
