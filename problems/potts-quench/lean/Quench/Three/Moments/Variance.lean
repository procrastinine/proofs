module

public import Quench.Three.Spin.Exponential
public import Quench.Three.Short.Window
public import Quench.Three.Moments.Moment
public import Quench.Potts.Columns.FieldSmall

/-!
# A static estimate at unit aspect ratio in the rotated quantum trace
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Real SpinTorus Spectral Modular FK Spatial.Field
open scoped Classical

variable {f : Colour → ℝ} {n j K : ℕ} {β U r B D t : ℝ}
local notation "A" => meanSpin normalization

theorem site_bound (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, 0 < β → |velocity ell*β-n| ≤ 1 →
      (Spatial.timeMode (bulkEnergy Colour) β f 0 0 n).re ≤ R * A f n := by
  obtain ⟨C,hC,h⟩ := (short_square hf hv).rows hf hv
    (show (59:ℝ)/60 < 99/100 by norm_num) (le_refl (0:ℝ)) (by norm_num)
  obtain ⟨c,hc,hl⟩ := spin_lower hf hv (by norm_num : (29:ℝ)/30 < 59/60)
  refine ⟨C+1/c,by positivity,?_⟩
  filter_upwards [Period.discrete 0,Window.size,growth_ge,eventually_gt_atTop 0]
    with n hd hs hg hn
  intro β hβ ht
  let : NeZero n := ⟨hn.ne'⟩
  let S := Kubo.basis Colour n
  have ho : S.Orthonormal := Kubo.basis_orthonormal _ _
  have he := (hd S ho n le_rfl ((Nat.cast_le.mpr hs.1).trans hs.2) β hβ.le ht
    (bulkEnergy Colour) f hv 0).trans (Window.cost_le _ _)
  have hi : Spatial.included n 0 := by unfold Spatial.included;omega
  rw [Spatial.cutMode,Period.observed,ite_eq_left hi,ite_eq_left hi,Int.natAbs_zero] at he
  have ha : 0 ≤ A f n := (full_positive hf hv n hn).le
  have hx : S.squareMode ell f 0 0 (n-0) / S.squareSize ell n ≤ C*A f n := by
    have hz := S.squareSize_ge calibrated n
    rw [div_le_iff₀ (one_pos.trans_le hz)]
    exact ((Period.row_bound ho hf hg 0 hn).trans (h n 0 hn).1).trans
      (le_mul_of_one_le_right (by positivity) hz)
  have hy := power_cost (B := 1) zero_le_one hc one_pos hn (hl n hn)
    (show 1*A f n ≤ A f n by simp)
  have hw := rpow_le_one_of_one_le_of_nonpos (show (1:ℝ) ≤ n by exact_mod_cast hn)
    (show -(1/240:ℝ) ≤ 0 by norm_num)
  simp only [one_mul] at hy
  rw [add_mul]
  exact (sub_le_iff_le_add'.mp (le_of_abs_le he)).trans (add_le_add hx
    (hy.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hw) ha)))

theorem static_partition (hK : 0 < K) : ∃ U : ℝ, 1 ≤ U ∧
    ∀ n j : ℕ, 0 < j → j ≤ n → n ≤ K*j → ∀ β, (j:ℝ)/2 ≤ velocity ell*β →
      velocity ell*β ≤ 2*j → Z₀ Colour β n ≤ U := by
  obtain ⟨W,hW,hw⟩ := bounded_heat (1/(2*K)) (by positivity)
  refine ⟨max 1 (exp (2*penalty Colour)*W), le_max_left _ _, ?_⟩
  intro n j hj hjn hn β ht hβ
  have h₀ : 0 ≤ velocity ell*β := (by positivity : (0:ℝ) ≤ (j:ℝ)/2).trans ht
  have h₁ : 1/(2*(K:ℝ))*n ≤ velocity ell*β := by
    refine le_trans ?_ ht
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (n:ℝ) ≤ K*j by exact_mod_cast hn]
  have h₂ := calibrated.partition_le (hj.trans_le hjn) h₀
    (hβ.trans (by gcongr : (2:ℝ)*j ≤ 2*n))
  rw [mul_div_cancel_left₀ _ speed_pos.ne'] at h₂
  exact le_max_of_le_right (h₂.trans
    (mul_le_mul_of_nonneg_left (hw _ _ h₁) (exp_pos _).le))

theorem marked_floor (hn : 0 < n) (hβ : 0 ≤ β) : 1 ≤ Z₀ Colour β n := by
  have h := (heatSize_ge Colour calibrated.ang calibrated.acute n _).trans
    (calibrated.heatSize_le hn (mul_nonneg speed_pos.le hβ))
  rw [mul_div_cancel_left₀ _ speed_pos.ne'] at h
  exact h

end Quench.Potts.Three.Magnetic
end
