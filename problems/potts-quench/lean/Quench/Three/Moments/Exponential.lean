module

public import Quench.Three.Moments.Iteration

/-!
# Exponential integrability of a thermal spin column on every long ring

A single site is marked at every imaginary time. The choice of site,
the circumference above the thermal length and an error of one lattice
unit in that length are all uniform.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Real SpinTorus Spectral Modular FK Spatial.Field
open scoped Classical

variable {f : Colour → ℝ} {n j K : ℕ} {β U r B D t : ℝ}
local notation "A" => meanSpin normalization

theorem point_exponential (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    PointExponential f := by
  obtain ⟨s,D,hs,hD,h⟩ := Point.iterate hf hv
  obtain ⟨U,hu,hw⟩ := static_partition (show 0 < 1 by omega)
  have hU := zero_lt_one.trans_le hu
  refine ⟨s,D*U,hs,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  intro β ht L hl j y hy
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h₀,h₁⟩ := abs_le.mp ht
  have hp : 0 < velocity ell*β := by linarith
  have hβ := pos_of_mul_pos_right hp speed_pos.le
  let τ := β/n
  have he : (n:ℝ)*τ = β := by unfold τ;field_simp
  have hm : Point.Match τ n := by
    rw [Point.Match,he]
    exact ⟨by unfold τ;positivity, by linarith,by linarith,ht⟩
  have hd := h n τ hm y hy
  rw [Point.square,Spatial.Field.P,he,Point.scale,← div_eq_mul_inv] at hd
  have hz := hw n n hn' le_rfl (by simp) β (by linarith) (by linarith)
  let b := y / √(A f n)
  have h₂ := marked_floor (show 0 < 2*n by omega) hβ.le
  refine ((le_mul_of_one_le_right (Z_nonneg hβ.le b j f) h₂).trans
    (shorten hβ.le b j (0:Fin n) f hl)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hd hz (Kubo.partition_pos _ _ _).le hD.le) (Kubo.partition_pos _ _ _).le

end Quench.Potts.Three.Magnetic
end
