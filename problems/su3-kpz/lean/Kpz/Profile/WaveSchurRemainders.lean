module

public import Kpz.Profile.WaveSchurMoments

/-!
# Truncating the first two moments from the right
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


def excess (t : ℝ) (n : ℕ) := A.first t n - (A.s n - A.center t)

def deficit (t : ℝ) (n : ℕ) := A.area t + (A.s n - A.center t)^2/2 - A.second t n

lemma first_prefix (t : ℝ) (n : ℕ) :
    A.first t n = -A.h * (∑ j ∈ range (n+1), ((j:ℝ)-n)*law A.L t j) := by
  rw [first,coeff,Axis.mean Picard.flow A.length_pos.le]
  simp only [sub_mul,Finset.sum_sub_distrib,← mul_sum,law,coeff,moment,pow_one]
  rw [cumulative Picard.flow A.length_pos.le]
  ring

lemma second_prefix (t : ℝ) (n : ℕ) :
    A.second t n = A.h^2 * (∑ j ∈ range (n+1), ((j:ℝ)-n)^2*law A.L t j)/2 := by
  rw [second,coeff,squares Picard.flow A.length_pos.le]
  have he (j : ℕ) : ((j:ℝ)-n)^2*law A.L t j = (j:ℝ)^2*law A.L t j -
      2*(n:ℝ)*((j:ℝ)*law A.L t j)+(n:ℝ)^2*law A.L t j := by ring
  simp only [he]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← mul_sum,law,coeff,moment,pow_one]
  rw [cumulative Picard.flow A.length_pos.le]
  ring

lemma first_end (t : ℝ) : Tendsto (A.excess t) atTop (𝓝 0) := by
  let a := fun n j : ℕ => ((j:ℝ)-n)*law A.L t j
  obtain ⟨hp,hm,_,hv,_⟩ := probability A.length_pos.le t
  have hh (n : ℕ) : HasSum (a n) (perimeter A.L t - n) := by
    simpa only [a,sub_mul,mul_one] using hv.sub (hm.mul_left (n:ℝ))
  have hd := truncated hv.summable hh (by
    intro n j hj
    have hj' : (n:ℝ) ≤ j := by exact_mod_cast hj.le
    exact ⟨mul_nonneg (sub_nonneg.mpr hj') (hp j),
      mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (hp j)⟩)
  have hl := hd.const_mul A.h
  rw [mul_zero] at hl
  apply hl.congr'
  refine .of_forall (fun n => ?_)
  rw [excess,first_prefix,center,s]
  unfold a
  ring

lemma second_end (t : ℝ) : Tendsto (A.deficit t) atTop (𝓝 0) := by
  let a := fun n j : ℕ => ((j:ℝ)-n)^2*law A.L t j
  obtain ⟨hp,hm,_,hv,_⟩ := probability A.length_pos.le t
  have h₂ : HasSum (fun j : ℕ => (j:ℝ)^2*law A.L t j) (spread A.L t + perimeter A.L t^2) :=
    second_moment Picard.flow A.length_pos.le (initial_scale _ A.length_pos.le) t
  have hh (n : ℕ) : HasSum (a n) (spread A.L t + (perimeter A.L t - n)^2) := by
    convert (h₂.sub (hv.mul_left (2*(n:ℝ)))).add (hm.mul_left ((n:ℝ)^2)) using 1
    · funext j
      unfold a
      ring
    ring
  have hd := truncated h₂.summable hh (by
    intro n j hj
    have hj' : (n:ℝ) ≤ j := by exact_mod_cast hj.le
    exact ⟨mul_nonneg (sq_nonneg _) (hp j),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hj')
        (sub_le_self _ (Nat.cast_nonneg _)) 2) (hp j)⟩)
  have hl := (hd.const_mul (A.h^2)).div_const 2
  rw [mul_zero,zero_div] at hl
  apply hl.congr'
  refine .of_forall (fun n => ?_)
  rw [deficit,second_prefix,center,s,area]
  unfold a
  ring

lemma excess_nonneg (t : ℝ) (n : ℕ) : 0 ≤ A.excess t n := by
  apply le_of_tendsto (A.first_end t)
  filter_upwards [eventually_ge_atTop n] with j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply le_trans _ ih
    rw [excess,excess,first_step,step]
    linarith only [mul_le_mul_of_nonneg_left (A.cdf_le t j) A.pos.le]

lemma deficit_nonneg (t : ℝ) (n : ℕ) : 0 ≤ A.deficit t n := by
  apply le_of_tendsto (A.second_end t)
  filter_upwards [eventually_ge_atTop n] with j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply le_trans _ ih
    have he : A.deficit t j - A.deficit t (j+1) =
        A.h*((A.excess t j+A.excess t (j+1))/2) := by
      rw [deficit,deficit,second_step,excess,excess,step]
      ring
    exact sub_nonneg.mp (he.symm ▸ (mul_nonneg A.pos.le
      (div_nonneg (add_nonneg (A.excess_nonneg t j) (A.excess_nonneg t (j+1))) (by norm_num))))

lemma first_right {t : ℝ} {K : ℝ} (ht : A.TiltBound t K) {n : ℕ} (hn : 0 ≤ A.s n) :
    A.excess t n ≤ 4*tailCost K*exp (-A.s n) := by
  rw [show (4:ℝ)*tailCost K = 2*(2*tailCost K) by ring]
  refine A.from_right (mul_nonneg (by norm_num) (cost_positive K).le) (A.first_end t)
    (fun j hj => ?_) hn
  rw [excess,excess,first_step,step]
  linarith only [mul_le_mul_of_nonneg_left (A.right_tail ht hj) A.pos.le]

lemma second_right {t : ℝ} {K : ℝ} (ht : A.TiltBound t K) {n : ℕ} (hn : 0 ≤ A.s n) :
    A.deficit t n ≤ 8*tailCost K*exp (-A.s n) := by
  rw [show (8:ℝ)*tailCost K = 2*(4*tailCost K) by ring]
  refine A.from_right (mul_nonneg (by norm_num) (cost_positive K).le) (A.second_end t)
    (fun j hj => ?_) hn
  have hp := mul_le_mul_of_nonneg_left (A.first_right ht hj) A.pos.le
  have he := mul_le_mul_of_nonneg_left (A.cdf_le t j) (sq_nonneg A.h)
  rw [excess] at hp
  rw [deficit,deficit,second_step,step,first_step]
  linarith only [hp,he]

end Mesh

end Kpz.Profile.Schur
