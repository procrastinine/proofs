module

public import Quench.Three.Spin.ThreeMatrix

/-!
# A common spin normalization at every circumference

The largest weighted mean-square spin up to a reference size is a
positive normalization. It agrees with the mean-square spin at every
record size, and between records it compensates for precisely the loss
in the comparison with smaller rectangles.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus FK Spectral RowSpectrum

variable {γ ζ r B : ℝ} {N m n : ℕ} {f : Colour → ℝ}

def ceiling (f : Colour → ℝ) (γ : ℝ) (N : ℕ) :=
  (range (N+1)).sup' (by simp) (Sparse.scale (meanSpin normalization f) γ) / (N:ℝ)^γ

theorem ceiling_mul (f : Colour → ℝ) (γ : ℝ) (hN : 0 < N) :
    ceiling f γ N * (N:ℝ)^γ =
      (range (N+1)).sup' (by simp) (Sparse.scale (meanSpin normalization f) γ) :=
  div_mul_cancel₀ _ (by positivity)

theorem scale_le_ceiling (f : Colour → ℝ) (γ : ℝ) (hN : 0 < N) (hm : m ≤ N) :
    Sparse.scale (meanSpin normalization f) γ m ≤ ceiling f γ N * (N:ℝ)^γ := by
  rw [ceiling_mul f γ hN]
  exact Finset.le_sup' _ (mem_range.mpr (by omega))

theorem mean_le_ceiling (f : Colour → ℝ) (γ : ℝ) (hN : 0 < N) :
    meanSpin normalization f N ≤ ceiling f γ N := by
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^γ by positivity)
  rw [mul_comm _ (ceiling _ _ _)]
  exact scale_le_ceiling f γ hN le_rfl

theorem mean_pos (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hN : 0 < N) :
    0 < meanSpin normalization f N := by
  obtain ⟨c,_,hc,_,h⟩ := bounds
  exact (show 0 < c/N by positivity).trans_le (h f hf hv N hN).1

theorem ceiling_pos (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (γ : ℝ) (hN : 0 < N) :
    0 < ceiling f γ N := (mean_pos hf hv hN).trans_le (mean_le_ceiling f γ hN)

theorem ceiling_le (hN : 0 < N) {K : ℝ} (h : Sparse.Usable (meanSpin normalization f) γ K N) :
    ceiling f γ N ≤ K * meanSpin normalization f N := by
  unfold ceiling
  rw [div_le_iff₀ (by positivity)]
  refine Finset.sup'_le _ _ fun j hj => ?_
  rw [mul_assoc, mul_comm (meanSpin _ _ _)]
  exact h j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem ceiling_record (hN : 0 < N) (h : Sparse.Usable (meanSpin normalization f) γ 1 N) :
    ceiling f γ N = meanSpin normalization f N := by
  exact le_antisymm (by simpa using ceiling_le hN h) (mean_le_ceiling f γ hN)

theorem ceiling_usable (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (γ : ℝ) (hN : 0 < N) :
    ∃ K : ℝ, 1 ≤ K ∧ Sparse.Usable (meanSpin normalization f) γ K N ∧
      K * meanSpin normalization f N = ceiling f γ N := by
  have hp := mean_pos hf hv hN
  refine ⟨_,(one_le_div hp).mpr (mean_le_ceiling f γ hN),fun j hj => ?_,
    div_mul_cancel₀ _ hp.ne'⟩
  rw [Sparse.scale,Sparse.scale,mul_comm ((N:ℝ)^γ), ← mul_assoc,div_mul_cancel₀ _ hp.ne']
  exact scale_le_ceiling f γ hN hj

theorem rpow_le_exp_twice {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (ha' : a ≤ 2) :
    x^a ≤ exp (2*x) := by
  rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos hx] : log x ≤ x) ha).trans (by nlinarith)

theorem ceiling_cost {K W : ℝ} (hW : 0 < W) (hK : 1 ≤ K)
    (hg : 1 < γ) (hz : 4*π/15 < ζ) (hu : ζ+γ ≤ 2) (hB : 0 < B) :
    W * B^ζ * max K (W*B^(ζ+γ)) ≤
      W * max 1 W * exp (4*B) * K := by
  have hz' : 0 ≤ ζ := by linarith [pi_pos]
  have hk := zero_lt_one.trans_le hK
  have hm : 1 ≤ max 1 W := le_max_left _ _
  have he : 1 ≤ exp (2*B) := one_le_exp_iff.mpr (by positivity)
  have hx : max K (W*B^(ζ+γ)) ≤ max 1 W * exp (2*B) * K := by
    refine max_le (le_mul_of_one_le_left hk.le (one_le_mul_of_one_le_of_one_le hm he)) ?_
    exact (mul_le_mul (le_max_right _ _) (rpow_le_exp_twice hB (by linarith) hu)
      (by positivity) (zero_le_one.trans hm)).trans
      (le_mul_of_one_le_right (by positivity) hK)
  have hp := rpow_le_exp_twice hB hz' (by linarith)
  calc
    _ ≤ W * exp (2*B) * (max 1 W * exp (2*B) * K) := by gcongr
    _ = _ := by rw [show 4*B=2*B+2*B by ring,exp_add]; ring

theorem ceiling_point (hg : 1 < γ) (hz : 4*π/15 < ζ) (hu : ζ+γ ≤ 2) :
    ∃ U : ℝ, 0 < U ∧ ∀ (f : Colour → ℝ), (∑ i, f i) = 0 → spinVariance f = 1 →
      ∀ N : ℕ, 0 < N → ∀ (n m : ℕ) [NeZero n] [NeZero m] (c B : ℝ), 0 < c → 0 < B →
        c*N ≤ (↑(min n m):ℝ) → (↑(max n m):ℝ) ≤ B*N →
        ∀ (i : Fin m) (p : Fin n), |correlation normalization f i p| ≤
          U * exp (4*B) * exp (4*B/c) * ((N:ℝ)/(max (span i) (span p)+1:ℕ))^(ζ+γ) *
            ceiling f γ N := by
  obtain ⟨W,hw,h⟩ := power hz
  have hp : 0 < ζ := (by positivity : 0 < 4*π/15).trans hz
  have ht := pointCost_pos (ζ+γ)
  refine ⟨pointCost (ζ+γ) * (W * max 1 W),by positivity,
    fun f hf hv N hN n m _ _ c B hc hB low high i p => ?_⟩
  obtain ⟨K,hK,hR,hA⟩ := ceiling_usable hf hv γ hN
  have h₁ := (h f).point calibrated hw hp.le (by linarith) hu
    (zero_lt_one.trans_le hK) hR hN hc hB low high i p
  rw [aspect] at h₁
  have h₂ := ceiling_cost hw hK hg hz hu hB
  have h₃ := mean_pos hf hv hN
  rw [← hA]
  exact h₁.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ ht.le)
      (exp_pos _).le) (by positivity)) h₃.le).trans_eq (by ring))

theorem ceiling_moment (hg : 1 < γ) (hz : 4*π/15 < ζ) (hu : ζ+γ ≤ 2) :
    ∃ U : ℝ, 0 < U ∧ ∀ (f : Colour → ℝ), (∑ i, f i) = 0 → spinVariance f = 1 →
      ∀ N : ℕ, 0 < N → ∀ (n m j : ℕ), 0 < j → j ≤ n → j ≤ m →
      ∀ (c B : ℝ), 0 < c → 0 < B →
        c*N ≤ (↑(min n m):ℝ) → (↑(max n m):ℝ) ≤ B*N →
          moment normalization f n m j ≤
            U * exp (4*B) * exp (penalty Colour*B/c) * ((N:ℝ)/j)^(ζ+γ) *
              ceiling f γ N := by
  obtain ⟨W,hw,h⟩ := power hz
  have hp : 0 < ζ := (by positivity : 0 < 4*π/15).trans hz
  refine ⟨W * max 1 W,by positivity,
    fun f hf hv N hN n m j hj hn hm c B hc hB low high => ?_⟩
  obtain ⟨K,hK,hR,hA⟩ := ceiling_usable hf hv γ hN
  have h₁ := (h f).uniform calibrated hw.le hp.le (by linarith)
    hR hN hj hn hm hc low high
  have h₂ := ceiling_cost hw hK hg hz hu hB
  have h₃ := mean_pos hf hv hN
  rw [← hA]
  exact h₁.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le) (by positivity)) h₃.le).trans_eq (by ring))

theorem ceiling_matrix (hg : 1 < γ) (hz : 4*π/15 < ζ) (hu : ζ+γ ≤ 2)
    (hr : 0 < r) (hB : 0 < B) :
    ∃ T : ℝ, 0 < T ∧ ∀ (f : Colour → ℝ), (∑ i, f i) = 0 → spinVariance f = 1 →
      ∀ N : ℕ, 0 < N → ∀ (n : ℕ) [NeZero n], r*N ≤ n → (n:ℝ) ≤ B*N →
      ∀ S : RowSpectrum Colour n, S.Orthonormal →
      ∀ K H δ : ℝ, 1 ≤ K → 1 ≤ H → 0 < δ → δ ≤ 1 →
        S.MatrixBound f ell K H (ζ+γ) (T * exp (T/δ + δ*K) * ceiling f γ N) := by
  obtain ⟨W,_,hw,_,h⟩ := bounds
  obtain ⟨U,hU,hp⟩ := ceiling_point hg hz hu
  have h₁ : 1 < ζ+γ := by linarith [pi_pos]
  obtain ⟨T,hT,ht⟩ := window_bound (B := B) calibrated bounded_heat hw hr h₁ hu
    (mul_pos hU (exp_pos _)) (4*(2*B)) (U := U * exp (4*(2*B)))
  refine ⟨T,hT,fun f hf hv N hN n _ hl he =>
    ht f hv N n _ hN hl he ((h f hf hv N hN).1.trans (mean_le_ceiling f γ hN)) ?_⟩
  exact fun m _ c hc => hp f hf hv N hN n m c (2*B) hc (by positivity)

end Quench.Potts.Three.Magnetic
