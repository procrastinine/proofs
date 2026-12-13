module

public import Quench.Potts.Analytic.ScaleInterior
public import Quench.Potts.Pressure.PressureWeight
public import Quench.Potts.Pressure.PressureFloor
public import Quench.Three.Contour.HarmonicBox

/-!
# Uniform control of the nonvanishing region inside the inversion strip
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Matrix Inversion

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l ε : ℝ}
  {P : Bulk l} (Ω : Vacuum (finRotate n) C) {z w : ℂ}

variable {δ T : ℝ}

def region (δ T : ℝ) := HarmonicBox.box 0 (1/2-δ/2) (-(T+1)) (T+1)

theorem region_interior (hd : 0 < δ) (hz : z ∈ region δ T) : |z.re| < 1/2 := by
  rw [abs_of_nonneg hz.1]
  linarith [hz.2.1]

theorem region_band (hd : 0 < δ) (hz : z ∈ region δ T) : z ∈ band := by
  exact ⟨hz.1,by linarith [hz.2.1]⟩

def good (C : Type*) [Fintype C] (n : ℕ) (δ T : ℝ) : Prop :=
  ∀ z ∈ region δ T, (q C-1)*‖scale z‖^(2*n) ≤ 1/2

theorem eventually_good (C : Type*) [Fintype C] [Nonempty C] (hd : 0 < δ)
    (hd' : δ < 1/4) (ht : 0 < T) : ∀ᶠ n : ℕ in atTop, good C n δ T := by
  have hc : IsCompact (region δ T) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨HarmonicBox.closed,HarmonicBox.bounded⟩
  have hne : (region δ T).Nonempty := by
    refine ⟨0,?_⟩
    simp only [region,HarmonicBox.box,Set.mem_ofPred_eq,Complex.zero_re,Complex.zero_im]
    exact ⟨le_rfl,by linarith,by linarith,by linarith⟩
  obtain ⟨u,hu,hmax⟩ := hc.exists_isMaxOn hne (f := fun z => ‖scale z‖) fun z hz =>
    (scale_diff (region_interior hd hz).le).continuousAt.norm.continuousWithinAt
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (scale_inside (region_interior hd hu))
  have hh : Tendsto (fun n : ℕ => (q C-1) * ‖scale u‖^(2*n)) atTop (𝓝 0) := by
    simp only [mul_comm 2, pow_mul]
    simpa using (hs.pow 2).const_mul (q C-1)
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  intro z hz
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) (hmax hz) _) (sub_nonneg.mpr (one_le_q (C := C)))) hn.le

theorem profile_ne (P : Bulk l) (ε : ℝ) (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hd : 0 < δ) (hg : good C n δ T)
    (hz : z ∈ region δ T) : profile Ω P ε z ≠ 0 := by
  rw [← norm_pos_iff,profile_norm]
  exact mul_pos ((exp_pos _).trans_le (entire_floor Ω.line hn hq hl hl'
    (region_interior hd hz).le (hg _ hz))) (exp_pos _)

end Quench.Potts.Pressure
end
