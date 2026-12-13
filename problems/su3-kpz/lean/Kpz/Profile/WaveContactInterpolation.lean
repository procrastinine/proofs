import Kpz.Profile.WaveContactKernel

/-!
# Decay along a curve of transported charges

Suppose the scalar products of a vector with every point of a
curve are bounded by a factor `δ²`. Comparing a short increment
with a chord of length proportional to `δ` retains a factor `δ`
as well as the distance between the two shifts. The comparison
uses only the rationality of the Gram matrix.
-/

noncomputable section

open Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Scatter.LocalRatio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {m : ℕ} {x y z B ε : ℝ} {V : ℝ → E}

variable {w : E} {W δ : ℝ}

theorem kernel_increment (he : 0 < ε) (hu : ε ≤ 1)
    (hb : ∀ t ∈ Ioo (-1:ℝ) 1, ‖V t‖ ≤ B)
    (hk : ∀ a ∈ Icc x (x+window (m+m+(m+m)) ε),
      LocalRatio (Ioo (-1) 1) ε m (fun t => ⟪V a,V t⟫_ℂ))
    (hx : x ∈ Ico (0:ℝ) 1) (hw : x+2*window (m+m+(m+m)) ε < 1)
    (hy : y ∈ Ico (0:ℝ) 1) (hxy : x < y) (hd : 0 < δ) (hδ : δ ≤ 1)
    (hw' : ‖w‖ ≤ W) (hf : ∀ a ∈ Ico (0:ℝ) 1, ‖⟪w,V a⟫_ℂ‖ ≤ W*B*δ^2) :
    ‖⟪w,V x-V y⟫_ℂ‖ ≤ 297*W*B*((↑(m+m+(m+m)):ℝ)+1)^7*δ*(y-x)/ε := by
  let n := m+m+(m+m)
  let N : ℝ := (n:ℝ)+1
  let h := window n ε*δ
  let z := x+h
  have hN : 1 ≤ N := by unfold N; simp
  have hN' : 0 < N := by linarith
  have hw₀ := window_pos he n
  have hh : 0 < h := mul_pos hw₀ hd
  have hw'₀ : h ≤ window n ε := mul_le_of_le_one_right hw₀.le hδ
  have hz : z ∈ Ico (0:ℝ) 1 := by
    unfold z
    change x+2*window n ε < 1 at hw
    exact ⟨by linarith [hx.1],by linarith⟩
  have hW : 0 ≤ W := (norm_nonneg _).trans hw'
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb x ⟨by linarith [hx.1],hx.2⟩)
  have hxy' : 0 < y-x := by linarith
  have hΔ (a : ℝ) (ha : a ∈ Ico (0:ℝ) 1) :
      ‖⟪w,V a-V x⟫_ℂ‖ ≤ 2*W*B*δ^2 := by
    rw [inner_sub_right]
    exact (norm_sub_le _ _).trans ((add_le_add (hf a ha) (hf x hx)).trans_eq (by ring))
  have hC : (y-x)/h*(2*W*B*δ^2) ≤ 8*W*B*N^7*δ*(y-x)/ε := by
    calc
      _ = 8*W*B*N*δ*(y-x)/ε := by
        change (y-x)/(ε/(4*N)*δ)*(2*W*B*δ^2) = _
        field_simp
        ring
      _ ≤ _ := by
        have hpow : N ≤ N^7 := le_self_pow₀ hN (by decide)
        gcongr
  rw [← neg_sub (V y),inner_neg_right,norm_neg]
  change _ ≤ 297*W*B*N^7*δ*(y-x)/ε
  rcases le_total h (y-x) with hr|hr
  · have hq : 1 ≤ (y-x)/h := (one_le_div hh).mpr hr
    refine (hΔ y hy).trans ((le_mul_of_one_le_left (by positivity) hq).trans (hC.trans ?_))
    gcongr
    norm_num
  let c := (((y-x)/h:ℝ):ℂ)
  let r := V y-V x-c • (V z-V x)
  have hR : ‖r‖ ≤ 289*B*N^7*δ*(y-x)/ε := by
    have hz' : z-x = h := by simp [z]
    have hs := kernel_secant hu hb (fun a (ha : a ∈ Icc x z) =>
      hk a ⟨ha.1,ha.2.trans (add_le_add_right hw'₀ x)⟩)
      hx hw hxy (show y ≤ z by unfold z; linarith) (hz'.le.trans hw'₀)
    rw [hz'] at hs
    refine hs.trans_eq ?_
    change 1156*B*N^8*(y-x)*(ε/(4*N)*δ)/ε^2 = _
    field_simp
    ring
  have hc : ‖c‖ = (y-x)/h := by
    rw [show c = (((y-x)/h:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ = ‖⟪w,r⟫_ℂ+c*⟪w,V z-V x⟫_ℂ‖ := by
      simp only [r,inner_sub_right,inner_smul_right,sub_add_cancel]
    _ ≤ ‖⟪w,r⟫_ℂ‖+‖c*⟪w,V z-V x⟫_ℂ‖ := norm_add_le _ _
    _ ≤ W*(289*B*N^7*δ*(y-x)/ε)+8*W*B*N^7*δ*(y-x)/ε := by
      rw [norm_mul,hc]
      exact add_le_add ((norm_inner_le_norm _ _).trans
        (mul_le_mul hw' hR (norm_nonneg _) hW))
        ((mul_le_mul_of_nonneg_left (hΔ z hz) (by positivity)).trans hC)
    _ = _ := by ring

end Kpz.Profile.Scatter.LocalRatio
