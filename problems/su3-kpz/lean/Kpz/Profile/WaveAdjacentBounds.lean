module

public import Kpz.Profile.WaveAdjacentTable
public import Kpz.Profile.WaveAdjacentConvex

/-!
# From the certified endpoints to all intermediate widths

The height samples are enclosed at integer indices. We first restore
the units of height and width, then use convexity on each interval of
the grid. Only the value at zero is needed again for the large widths.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Adjacent

variable {B : ℝ → ℝ} {y : ℝ}

namespace Grid

private def fits (B : ℝ → ℝ) (k : ℕ) : Prop :=
  (lower k:ℝ) ≤ 10^18 * B (point k) ∧ 10^18 * B (point k) ≤ (upper k:ℝ)

private lemma endpoint {a b i j : ℕ} (hab : a < b)
    (h₀ : fits B 0) (hi : fits B (4*i)) (hm : fits B (a+b)) (hj : fits B j)
    (he : upper (4*i) + upper 0 - 2*lower (a+b) - price (2*i) ≤
      ((b:ℤ)-a) * (lower (a+b) - upper j)) :
    point 2 * (B (2*point (2*i)) + B 0 - 2*B ((point (2*a)+point (2*b))/2) -
      2*point (2*i)*ceiling) ≤
    (point (2*b)-point (2*a)) * (B ((point (2*a)+point (2*b))/2) - B (point j)) := by
  have hk : (upper (4*i):ℝ) + upper 0 - 2*lower (a+b) - price (2*i) ≤
      ((b:ℝ)-a) * (lower (a+b) - (upper j:ℝ)) := by exact_mod_cast he
  have hv := mul_le_mul_of_nonneg_left (sub_le_sub hm.1 hj.2)
    (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast hab.le))
  have hu := hi.2
  have hz := h₀.2
  have ht := hm.1
  rw [show 2*point (2*i) = point (4*i) by unfold point; push_cast; ring,
    show (point (2*a)+point (2*b))/2 = point (a+b) by unfold point; push_cast; ring]
  rw [show point 0 = 0 by norm_num [point]] at hz
  have ep : (price (2*i) : ℝ) = 10^18 * point (4*i) * ceiling := by
    unfold price point ceiling
    push_cast
    ring
  rw [ep] at hk
  unfold point at hv hu ht hk ⊢
  push_cast at *
  linarith only [hv,hu,hz,ht,hk]

private lemma interior {a : ℕ} {xs : List ℕ} (h : ConvexOn ℝ univ B) (h₀ : fits B 0)
    (hy : 0 < y) (hy' : y ≤ 1.2) (ha : point (2*a) < y) (hc : checked a xs = true)
    (hv : ∀ k ∈ nodes a xs, fits B k) : ratio B y ≤ ceiling := by
  induction xs generalizing a with
  | nil =>
    simp only [checked,decide_eq_true_eq] at hc
    subst a
    norm_num [point] at ha
    linarith
  | cons b xs ih =>
    rw [checked,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hab,hs,hl,hr⟩,rest⟩ := hc
    rw [nodes] at hv
    have ht : ∀ k ∈ nodes b xs, fits B k := fun k hk => hv k (by simp [hk])
    rcases le_or_gt y (point (2*b)) with hb|hb
    · have hu : fits B (4*b) := ht _ (by cases xs <;> simp [nodes])
      have hm := hv (a+b) (by simp)
      have h₁ := endpoint hab h₀ (hv (4*a) (by simp)) hm (hv (a+b+2) (by simp)) hl
      have h₂ := endpoint hab h₀ hu hm (hv (a+b-2) (by simp)) hr
      have hab' : point (2*a) < point (2*b) := ha.trans_le hb
      apply between h hy hab' ha.le hb (show 0 < point 2 by norm_num [point])
      · rw [show (point (2*a)+point (2*b))/2 + point 2 = point (a+b+2)
            by unfold point; push_cast; ring]
        exact h₁
      · rw [show (point (2*a)+point (2*b))/2 - point 2 = point (a+b-2)
            by unfold point; rw [Nat.cast_sub hs]; push_cast; ring]
        exact h₂
    · exact ih hb rest ht

theorem bound (hc : Calibrated B) (h : ConvexOn ℝ univ B) (hmin : B 0 ≤ B y)
    (hy : 0 < y) (hy' : y ≤ 1.2) : ratio B y ≤ ceiling := by
  have hv : ∀ k ∈ 0 :: nodes 2335 knots, fits B k :=
    fun k hk => enclose hk (hc k hk)
  have hz := hv 0 (by simp)
  rcases le_or_gt y (point (2*2335)) with hh|hh
  · apply first h hmin hy hh
    have hl := hz.1
    have hu := (hv (4*2335) (by simp [knots,nodes])).2
    have he : (upper (4*2335):ℝ) - lower 0 ≤ price (2*2335) := by exact_mod_cast initial
    norm_num only [point,Nat.cast_zero,Nat.cast_ofNat,Nat.cast_mul,zero_div] at hl hu ⊢
    unfold price at he
    push_cast at he
    unfold ceiling
    linarith only [hl,hu,he]
  · exact interior h hz hy hy' hh table (fun k hk => hv k (by simp [hk]))

theorem origin (hc : Calibrated B) : B 0 ≤ 0.576 := by
  have hh : 0 ∈ 0 :: nodes 2335 knots := by simp
  have hu := (enclose hh (hc 0 hh)).2
  rw [show point 0 = 0 by norm_num [point]] at hu
  have he : (upper 0:ℝ) ≤ 576000000000000000 := by exact_mod_cast finalBound
  linarith only [hu,he]

end Grid

end Kpz.Profile.Adjacent
