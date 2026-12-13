module

public import Quench.Three.Short.Point
public import Quench.Three.Spin.AllLengths

/-!
# Changing the periods in an integrable square estimate

The extra power from a change of scale cancels between the block
estimate and the ratio of full-square means. A fixed range of
aspect ratios costs only a bounded constant.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open SpinTorus FK Spectral Real
open scoped Classical

variable {f : Colour → ℝ} {N m n j : ℕ} {u B C : ℝ}


theorem scale_means (hf : ∑ i, f i = 0)
    (hv : spinVariance f = 1) (hu : 59/60 < u) (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ N n : ℕ, 0 < N → 0 < n → (n:ℝ) ≤ B*N →
      meanSpin normalization f n ≤ K * ((N:ℝ)/n)^u * meanSpin normalization f N := by
  obtain ⟨C,hC,hc⟩ := power (show 4*π/15 < 2 by linarith [pi_lt_four])
  obtain ⟨K,hK,hk⟩ := all_scales hf hv (show 29/30 < u by linarith)
  have hb := zero_lt_one.trans_le hB
  have hp : 0 < u := by linarith
  refine ⟨max K (C*B^(2:ℝ)*B^u),hK.trans_le (le_max_left _ _),fun N n hN hn h' => ?_⟩
  have h₀ := meanSpin_nonneg calibrated f N
  rcases le_total n N with h₁|h₁
  · refine (hk n N hn h₁).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) h₀
  refine ((hc f).growth calibrated N n hN h₁).trans
    (mul_le_mul_of_nonneg_right ?_ h₀)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [mul_assoc,← mul_rpow (by positivity) (by positivity)]
  have h₂ : 1 ≤ B*((N:ℝ)/n) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact h'
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_rpow h₂ hp.le))
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact h'

theorem ShortSquare.rectangle (h : ShortSquare f) (hf : ∑ i, f i = 0)
    (hv : spinVariance f = 1) (hu : 59/60 < u) (hu' : u < 1) (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N m n j : ℕ), 0 < N →
      (N:ℝ) ≤ B*(min m n : ℕ) → (↑(max m n) : ℝ) ≤ B*N →
      0 < j → j ≤ m → j ≤ n → moment normalization f n m j ≤
        K * ((N:ℝ)/j)^u * meanSpin normalization f N := by
  obtain ⟨C,hC,hc⟩ := h u hu hu'
  obtain ⟨K,hK,hk⟩ := scale_means hf hv hu hB
  have hb := zero_lt_one.trans_le hB
  refine ⟨exp (penalty Colour * B * B) * C * K,by positivity,
    fun N m n j hN hl hh hj hm hn => ?_⟩
  have hj' := le_min hn hm
  have hp := hj.trans_le hj'
  rw [min_comm] at hl
  rw [max_comm] at hh
  have h₀ := meanSpin_nonneg calibrated f N
  have ht := hk N (min n m) hN hp ((Nat.cast_le.mpr min_le_max).trans hh)
  have he : exp (penalty Colour * (max n m:ℕ) / (min n m:ℕ)) ≤
      exp (penalty Colour * B * B) := by
    have h₁ := penalty_nonneg Colour
    rw [exp_le_exp,div_le_iff₀ (by positivity)]
    calc
      _ ≤ penalty Colour * (B*(N:ℝ)) := by gcongr
      _ ≤ penalty Colour * (B*(B*(min n m:ℕ))) := by gcongr
      _ = _ := by ring
  refine (moment_rectangle calibrated f hj hn hm).trans ((mul_le_mul he
    ((hc _ _ hj hj').trans (mul_le_mul_of_nonneg_left ht (by positivity)))
      (moment_nonneg calibrated f _ _ _) (exp_pos _).le).trans_eq ?_)
  have h' : ((min n m:ℕ):ℝ) ≠ 0 := by positivity
  have hs : (((min n m:ℕ):ℝ)/j)^u * ((N:ℝ)/(min n m:ℕ))^u = ((N:ℝ)/j)^u := by
    rw [← mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [← hs]
  ring

theorem ShortSquare.point (h : ShortSquare f) (hf : ∑ i, f i = 0)
    (hv : spinVariance f = 1) (hu : 59/60 < u) (hu' : u < 1) (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N m n : ℕ) [NeZero m] [NeZero n], 0 < N →
      (N:ℝ) ≤ B*(min m n : ℕ) → (↑(max m n) : ℝ) ≤ B*N →
      ∀ (i : Fin m) (p : Fin n), |SpinTorus.correlation normalization f i p| ≤
        K * ((N:ℝ)/(max (span i) (span p)+1:ℕ))^u * meanSpin normalization f N := by
  obtain ⟨K,hK,hk⟩ := h.rectangle hf hv hu hu' (show 1 ≤ 2*B by linarith)
  have hb := zero_lt_one.trans_le hB
  let R := 4+B*B
  have hr : 4 ≤ R := le_add_of_nonneg_right (by positivity)
  have hr' : 0 < R := by linarith
  have hp : 0 < pointFactor R u := by
    have := smoothing_pos
    unfold pointFactor
    positivity
  refine ⟨pointFactor R u * K,by positivity,fun N m n _ _ hN hl hh i p => ?_⟩
  have h₀ := meanSpin_nonneg calibrated f N
  have ha : (↑(max m n):ℝ) ≤ R*(min m n:ℕ) := by
    calc
      _ ≤ B*(B*(min m n:ℕ)) := hh.trans (mul_le_mul_of_nonneg_left hl hb.le)
      _ ≤ R*(min m n:ℕ) := by rw [← mul_assoc];gcongr;exact le_add_of_nonneg_left (by norm_num)
  have hm : (m:ℝ) ≤ R*n := ((Nat.cast_le.mpr (le_max_left _ _)).trans ha).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) hr'.le)
  have hn : (n:ℝ) ≤ R*m := ((Nat.cast_le.mpr (le_max_right _ _)).trans ha).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) hr'.le)
  refine (point_bound calibrated f i p hr hm hn (by linarith : 0 ≤ u) (by linarith)
    (mul_nonneg hK.le h₀) (N := N) ?_).trans_eq (by ring)
  intro a b hab hab' j hj hja hjb
  rw [min_comm a b] at hab
  rw [max_comm a b] at hab'
  rw [min_comm n m] at hab
  rw [max_comm n m] at hab'
  have h₁ : (↑(min m n):ℝ) ≤ 2*(min b a:ℕ) := by exact_mod_cast hab
  have h₂ : (↑(max b a):ℝ) ≤ B*N := (Nat.cast_le.mpr hab').trans hh
  have h₃ : (N:ℝ) ≤ 2*B*(min b a:ℕ) :=
    (hl.trans (mul_le_mul_of_nonneg_left h₁ hb.le)).trans_eq (by ring)
  have h₄ : (↑(max b a):ℝ) ≤ 2*B*N := h₂.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  exact (hk N b a j hN h₃ h₄ hj hjb hja).trans_eq (by ring)

end Quench.Potts.Three.Magnetic
end
