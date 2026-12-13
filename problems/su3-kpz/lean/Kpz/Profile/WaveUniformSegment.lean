module

public import Kpz.Profile.WaveUniformHalving
public import Kpz.Profile.WaveUniformAverage

/-!
# Relative errors on long segments

For a segment longer than the cutoff use a dyadic subdivision to put
the shorter comparison length between the cutoff and twice that value.
This retains a fixed factor in the estimate at every length.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open MeasureTheory
open scoped ENNReal

namespace Segment

variable {d H h t s l : ℝ} {e : ℝ → ℝ}

def radius (H : ℝ) := H^(-(1/4:ℝ)) / 2

def cutoff (H : ℝ) := H^(7/8:ℝ)

/-- The estimate on short intervals is transferred to longer intervals
using the two directions on each grid. -/
structure Relative (e : ℝ → ℝ) (d H l : ℝ) (R : ℝ := radius H) : Prop where
  directions : Realized e
  short : ∀ s, H^2 ≤ s → e s ≤ 10^9 *
    (R ^ 2 * s + l^2 * (H^2/s)^(1/3:ℝ) + 1/d)

lemma near {c : ℝ} (hc : 0 < c) (ht : c ≤ t) :
    ∃ (m : ℕ) (s : ℝ), 0 < m ∧ c ≤ s ∧ s ≤ 2*c ∧ t = m*s := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    ((one_le_div hc).mpr ht) (by norm_num : (1:ℝ) < 2)
  let m := (2:ℕ)^n
  have hm : 0 < m := by unfold m; positivity
  have hm' : (m:ℝ) = 2^n := by unfold m; norm_cast
  refine ⟨m,t/m,hm,?_,?_,(mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)).symm⟩
  · rw [le_div_iff₀ (by positivity),hm',mul_comm]
    exact (le_div_iff₀ hc).mp hn
  · rw [div_le_iff₀ (by positivity),hm']
    rw [pow_succ,div_lt_iff₀ hc] at hn'
    linarith only [hn']

private lemma cutoff_terms (hH : 0 < H) (hu : H ≤ 1)
    (hs : cutoff H ≤ s) (hs' : s ≤ 2*cutoff H) :
    H^2 ≤ s ∧ radius H ^ 2 * s ≤ H^(3/8:ℝ) ∧
      (H^2/s)^(1/3:ℝ) ≤ H^(3/8:ℝ) := by
  have hc : 0 < cutoff H := by unfold cutoff; positivity
  have hs₀ := hc.trans_le hs
  refine ⟨le_trans ?_ hs, ?_,?_⟩
  · rw [cutoff,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hH hu (by norm_num)
  · refine (mul_le_mul_of_nonneg_left hs' (sq_nonneg _)).trans ?_
    rw [radius,cutoff,div_pow,← Real.rpow_mul_natCast hH.le]
    have he : H^((-(1/4:ℝ))*(↑(2:ℕ):ℝ)) * H^(7/8:ℝ) = H^(3/8:ℝ) := by
      rw [← Real.rpow_add hH]; norm_num
    linarith only [he,show 0 ≤ H^(3/8:ℝ) by positivity]
  · have hk := div_le_div_of_nonneg_left (sq_nonneg H) hc hs
    refine (Real.rpow_le_rpow (by positivity) hk (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
    rw [cutoff,← Real.rpow_two,← Real.rpow_sub hH,← Real.rpow_mul hH.le]
    norm_num

private lemma short_root {a b c : ℝ} (hl : 1 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ 10^9 * (a^2+l^2*a^2+b^2)) :
    16*√c ≤ 10^7*l^2*(a+b) := by
  have hl' := zero_lt_one.trans_le hl
  have hi := one_le_pow₀ (n := 2) hl
  have hu : √c ≤ 10^5*l*(a+b) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hc.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg a),
      mul_le_mul_of_nonneg_right hi (sq_nonneg b),sq_nonneg a,sq_nonneg b,
      show 0 ≤ l^2*a*b by positivity]
  have hh : l ≤ l^2 := by nlinarith only [hl]
  linarith only [hu,mul_le_mul_of_nonneg_right hh (add_nonneg ha hb),
    show 0 ≤ l*(a+b) by positivity]

theorem Relative.long (he : Relative e d H l) (hd : 0 < d) (hH : 0 < H)
    (hu : H ≤ 1) (hl : 1 ≤ l) (ht : cutoff H ≤ t) :
    e t ≤ 10^7*l^2*(H^(3/16:ℝ) + d^(-(1/2:ℝ))) := by
  obtain ⟨m,s,hm,hs,hs',rfl⟩ := near (by unfold cutoff; positivity) ht
  have hs₀ : 0 < s := lt_of_lt_of_le (by unfold cutoff; positivity) hs
  obtain ⟨hh,ha,hb⟩ := cutoff_terms hH hu hs hs'
  refine (he.directions.multiple s hs₀ m hm).trans (short_root hl (by positivity) (by positivity) ?_)
  rw [← Real.rpow_mul_natCast hH.le,← Real.rpow_mul_natCast hd.le,
    show (3/16:ℝ)*(↑(2:ℕ):ℝ) = 3/8 by norm_num,
    show (-(1/2:ℝ))*(↑(2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one,← one_div]
  exact (he.short _ hh).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left hb (sq_nonneg l))) le_rfl) (by norm_num))

def error (d H : ℝ) :=
  d^(-(1/2:ℝ))*H^(-(13/32:ℝ)) + d^(-(3/4:ℝ))*H^(-(1/2:ℝ))

lemma error_pos (hd : 0 < d) (hH : 0 < H) : 0 < error d H := by
  unfold error
  positivity

private lemma square_error (hd : 0 < d) (hH : 0 < H) :
    (H^(3/16:ℝ) + d^(-(1/2:ℝ))) / H / d ≤ error d H ^ 2 := by
  let a := d^(-(1/2:ℝ))*H^(-(13/32:ℝ))
  let b := d^(-(3/4:ℝ))*H^(-(1/2:ℝ))
  have ha : a^2 = H^(3/16:ℝ)/H/d := by
    unfold a
    rw [mul_pow,← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hH.le,
      show -(1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,
      show -(13/32:ℝ)*(↑(2:ℕ):ℝ) = 3/16-1 by norm_num,Real.rpow_neg_one,
      Real.rpow_sub hH,Real.rpow_one]
    ring
  have hb : b^2 = d^(-(1/2:ℝ))/H/d := by
    unfold b
    rw [mul_pow,← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hH.le,
      show -(1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,
      show -(3/4:ℝ)*(↑(2:ℕ):ℝ) = -(1/2)-1 by norm_num,Real.rpow_neg_one,
      Real.rpow_sub hd,Real.rpow_one]
    ring
  change _ ≤ (a+b)^2
  rw [add_div,add_div,← ha,← hb]
  linarith only [show 0 ≤ a*b by unfold a b; positivity]

private lemma square_lower (hd : 0 < d) (hH : 0 < H) (hu : H ≤ 1) :
    1/d ≤ error d H ^ 2 := by
  have hm : H ≤ H^(3/16:ℝ) := by
    exact (Real.rpow_one H).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hH hu (by norm_num))
  exact (div_le_div_of_nonneg_right
    ((one_le_div hH).mpr (hm.trans (le_add_of_nonneg_right (by positivity)))) hd.le).trans
    (square_error hd hH)

private lemma segment_expense {u v : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (ht' : t ≤ u)
    (he : e t ≤ 10^7*l^2*v) (hb : u*v/d ≤ 2*(error d H)^2) :
    16*t*e t/d ≤ (10^5*l*error d H)^2 := by
  have h₁ := (mul_le_mul_of_nonneg_left he ht).trans (mul_le_mul_of_nonneg_right ht' (by positivity))
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 16)) hd.le
  have hf := mul_le_mul_of_nonneg_left hb (sq_nonneg l)
  simp only [div_eq_mul_inv] at h₂ hf ⊢
  linarith only [h₂,hf,mul_nonneg (sq_nonneg l) (sq_nonneg (error d H))]

theorem Relative.cost (he : Relative e d H l) (hd : 0 < d) (hH : 0 < H)
    (hu : H ≤ 1) (hl : 1 ≤ l) (ht : t ∈ Icc 0 (2/H)) :
    16*t*e t/d ≤ (10^5*l*error d H)^2 := by
  rcases ht.1.eq_or_lt with hz | hz
  · rw [← hz,mul_zero,zero_mul,zero_div]; exact sq_nonneg _
  rcases le_total (cutoff H) t with h|h
  · have hv : 0 ≤ H^(3/16:ℝ) + d^(-(1/2:ℝ)) := by positivity
    refine segment_expense hd ht.1 hv ht.2 (he.long hd hH hu hl h) ?_
    rw [div_mul_eq_mul_div,mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (square_error hd hH) (by norm_num)
  · have hi : t ≤ 1 :=
      h.trans (Real.rpow_le_one hH.le hu (by norm_num : (0:ℝ) ≤ 7/8))
    refine segment_expense hd ht.1 zero_le_one hi ?_ ?_
    · exact (he.directions.single _ hz).trans (by linarith only [one_le_pow₀ (n:=2) hl])
    · rw [one_mul]
      linarith only [square_lower hd hH hu,sq_nonneg (error d H)]

end Segment

end Kpz.Profile.UniformColour.Certificate
