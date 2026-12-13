import Kpz.Profile.WaveContactSecant

/-!
# Interpolation in the tracial Hilbert space

For a curve of transported charges, each entry of the Gram matrix
is a rational function of the second shift. Testing an interpolation
error against that same error gives a second order norm estimate
without any loss from the dimension of the auxiliary space.
-/

noncomputable section

open Set Real
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Scatter.LocalRatio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {m : ℕ} {x y z B ε : ℝ} {V : ℝ → E}

theorem kernel_secant (hu : ε ≤ 1)
    (hb : ∀ t ∈ Ioo (-1:ℝ) 1, ‖V t‖ ≤ B)
    (hk : ∀ a ∈ Icc x z, LocalRatio (Ioo (-1) 1) ε m (fun t => ⟪V a,V t⟫_ℂ))
    (hx : x ∈ Ico (0:ℝ) 1) (hw : x+2*window (m+m+(m+m)) ε < 1)
    (hy : x < y) (hz : y ≤ z) (hs : z-x ≤ window (m+m+(m+m)) ε) :
    ‖V y-V x-(((y-x)/(z-x):ℝ):ℂ) • (V z-V x)‖ ≤
      1156*B*((↑(m+m+(m+m)):ℝ)+1)^8*(y-x)*(z-x)/ε^2 := by
  let c : ℂ := (((y-x)/(z-x):ℝ):ℂ)
  let r := V y-V x-c • (V z-V x)
  have hkx := hk x ⟨le_rfl,hy.le.trans hz⟩
  have hky := hk y ⟨hy.le,hz⟩
  have hkz := hk z ⟨hy.le.trans hz,le_rfl⟩
  have hK : LocalRatio (Ioo (-1) 1) ε (m+m+(m+m)) (fun t => ⟪r,V t⟫_ℂ) := by
    refine ((hky.sub hkx).sub ((hkz.sub hkx).const_mul (conj c))).congr ?_
    intro t _
    simp only [r,inner_sub_left,inner_smul_left]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb x ⟨by linarith [hx.1],hx.2⟩)
  have hz' : 0 < z-x := by linarith
  have hy' : 0 < y-x := by linarith
  have he : 0 < ε := by
    obtain ⟨_,_,hD,_,_⟩ := hkx
    exact hD.pos
  change ‖r‖ ≤ _
  rcases (norm_nonneg r).eq_or_lt with h|h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ‖⟪r,r⟫_ℂ‖ := by rw [← sq,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg r)]
    _ = ‖⟪r,V y⟫_ℂ-⟪r,V x⟫_ℂ-c*(⟪r,V z⟫_ℂ-⟪r,V x⟫_ℂ)‖ := by
      rw [← inner_sub_right,← inner_sub_right,← inner_smul_right,← inner_sub_right]
    _ ≤ 1156*(‖r‖*B)*((↑(m+m+(m+m)):ℝ)+1)^8*(y-x)*(z-x)/ε^2 :=
      hK.secant hu (fun t ht => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hb t ht) h.le)) hx hw hy hz hs
    _ = _ := by ring

end Kpz.Profile.Scatter.LocalRatio
