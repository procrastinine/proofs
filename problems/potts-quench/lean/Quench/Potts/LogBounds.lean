module

public import Quench.Potts.Analytic.SineProjection
public import Quench.Potts.LogHorizontal
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The interpolation hypotheses for each microscopic row
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.RowLine.LogRow

open Real Set

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l Y : ℝ}
  {L : RowLine C (finRotate n)} {P : Bulk l} {z : ℂ}

variable (R : L.LogRow P Y)

open Interpolation

variable {T B a : ℝ}

include R in
theorem base_exp (ht : T ≤ Y) : exp (π*T) ≤ n := by
  have hn := R.H.length
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := (mul_le_mul_of_nonneg_right (L.base_le_small P hn R.H.count R.H.ang R.H.acute)
    (exp_pos (π*Y)).le).trans R.H.scale
  rw [one_div,inv_mul_le_iff₀ hp] at h
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht pi_pos.le)).trans (by linarith)

theorem seam_one (hz : z ∈ side Y) : ‖R.g z + R.g (z+1)‖ ≤ 1 := by
  rw [R.seam_eq hz,norm_mul,Complex.norm_ofNat]
  linarith [Branch.norm (R.seam_small hz), R.H.edge (side_re hz) (window_im hz).le]

theorem slab_tube (ha : |a| ≤ 1/8) (ht : T+1 ≤ Y) : slab a T ⊆ tube Y := by
  rintro s ⟨hx,hx',hy,hy'⟩
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

omit [Nonempty C] in
theorem weighted_analytic (ha : |a| ≤ 1/8) (ht : T+1 ≤ Y) :
    AnalyticOnNhd ℂ (weighted R.g T) (slab a T) :=
  fun w hw => (weight_analytic T w).mul (R.analytic _ (slab_tube ha ht hw))

omit [Nonempty C] in
theorem weighted_side_eq (T : ℝ) (w : ℂ) :
    weighted R.g T w + weighted R.g T (w+1) = weight T w * (R.g w + R.g (w+1)) := by
  rw [weighted,weighted,weight_add,mul_add]

theorem weighted_seam_one (hs : z ∈ side Y) (hy : |z.im| ≤ T) :
    ‖weighted R.g T z + weighted R.g T (z+1)‖ ≤ 4 := by
  rw [R.weighted_side_eq,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (R.seam_one hs)).trans (weight_le hy)

theorem weighted_seam (hs : z ∈ side Y) (hy : |z.im| ≤ T) (ht : T ≤ Y) :
    ‖weighted R.g T z + weighted R.g T (z+1)‖ ≤
      150000 / exp (π*T)^4 * exp (π*|z.im|)^4 := by
  rw [R.weighted_side_eq,norm_mul]
  refine (mul_le_mul (weight_le hy) (R.seam_bound hs) (norm_nonneg _) (by norm_num)).trans ?_
  have hb := R.base_exp ht
  have hp := (exp_pos _).trans_le hb
  have he : 8 * exp (π*|z.im|) / n ≤ 8 * exp (π*|z.im|) / exp (π*T) :=
    div_le_div_of_nonneg_left (by positivity) (exp_pos _) hb
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 4)
      (by norm_num : (0:ℝ) ≤ 9)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  field_simp
  norm_num

theorem weighted_middle (hz : z ∈ middle Y) (hy : z.im = 0) (ht : 0 ≤ T) (ht' : T ≤ Y) :
    ‖weighted R.g T z‖ ≤ 150000 / exp (π*T) := by
  have hh := R.centre_bound hz
  rw [hy,abs_zero,mul_zero,exp_zero,mul_one] at hh
  rw [weighted,norm_mul]
  refine (mul_le_mul (weight_le (z := z) (T := T) (by simpa [hy])) hh
    (norm_nonneg _) (by norm_num)).trans ((le_div_iff₀ (exp_pos _)).mpr ?_)
  have he := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' pi_pos.le)) R.H.pos.le
  linarith [R.H.scale]

theorem weighted_band (hb : z ∈ band) (hy : |z.im| = T) (ht : T+1 ≤ Y) :
    ‖weighted R.g T z‖ ≤ 64 := by
  rw [weighted,norm_mul]
  refine (mul_le_mul_of_nonneg_right (weight_end hy hb) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  have hh := R.horizontal (z := z) (by linarith)
  nlinarith [pi_lt_four,pi_pos]

theorem weighted_end (ha : |a| ≤ 1/8) (ht : T+1 ≤ Y) (hz : z ∈ slab a T)
    (hy : |z.im| = T) : ‖weighted R.g T z‖ ≤ 150000 := by
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  obtain ⟨hx,hx',hy₁,hy₂⟩ := hz
  rcases le_total z.re 0 with h|h
  · have hs : z ∈ side Y := ⟨by linarith,by linarith,by linarith,by linarith⟩
    have hb : z+1 ∈ band := by
      change (z+1).re ∈ Icc (0:ℝ) 1
      rw [Complex.add_re,Complex.one_re]
      constructor <;> linarith
    have hu := R.weighted_band hb (T := T) (by simpa) ht
    have hn := norm_sub_le (weighted R.g T z+weighted R.g T (z+1)) (weighted R.g T (z+1))
    rw [add_sub_cancel_right] at hn
    linarith [R.weighted_seam_one hs hy.le]
  rcases le_total z.re 1 with h'|h'
  · exact (R.weighted_band ⟨h,h'⟩ hy ht).trans (by norm_num)
  have hs : z-1 ∈ side Y := by
    simp [side,window]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hb : z-1 ∈ band := by
    change (z-1).re ∈ Icc (0:ℝ) 1
    rw [Complex.sub_re,Complex.one_re]
    constructor <;> linarith
  have hu := R.weighted_band hb (T := T) (by simpa) ht
  have he := R.weighted_seam_one (T := T) hs (by simpa using hy.le)
  rw [sub_add_cancel] at he
  have hn := norm_sub_le (weighted R.g T (z-1)+weighted R.g T z) (weighted R.g T (z-1))
  rw [add_sub_cancel_left] at hn
  linarith

theorem data (ha : |a| ≤ 1/8) (ht : 1 ≤ T) (ht' : T+1 ≤ Y) :
    Bounds (weighted R.g T) a T 150000 := by
  have hy := R.H.height
  refine ⟨by norm_num,ha,ht,R.weighted_analytic ha ht',
    R.weighted_middle (by norm_num [u,middle];exact hy) (by simp [u]) (by linarith) (by linarith),
    R.weighted_middle (by norm_num [Interpolation.v,middle];exact hy) (by simp [Interpolation.v]) (by linarith) (by linarith),
    fun _ hz he => R.weighted_end ha ht' hz he,?_⟩
  intro w hw hx
  have hu := slab_tube ha ht' hw
  have he : |w.re| < 1/4 := by rw [hx];linarith
  have hs : w ∈ side Y := ⟨(abs_lt.mp he).1,(abs_lt.mp he).2,hu.2.2⟩
  exact R.weighted_seam hs (abs_le.mpr hw.2.2) (by linarith)

end Quench.Potts.RowLine.LogRow
end
