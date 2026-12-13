module

public import Kpz.Profile.WaveSquareWindowBounds

/-!
# A two-sided derivative from forward increments

The horizontal extension is made first. The vertical drift can be
evaluated before the horizontal step or after both steps, with an error
proportional to the square root of the time increment. This provides
the two slopes even though the extension itself is one-sided.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r C A B : ℝ}

structure Increment (x z d f : E) (r C : ℝ) : Prop where
  control : ‖z-x‖ ≤ C*r
  initial : ‖z-x-r^2 • d‖ ≤ C*r^3
  terminal : ‖z-x-r^2 • f‖ ≤ C*r^3

theorem combine {x y z : E} {u v w : Bool → E} (hr : 0 ≤ r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₁ : ‖y-x-r^2 • u false‖ ≤ A*r^3 ∧ ‖y-x‖ ≤ A*r ∧ ∀ b, ‖v b-u b‖ ≤ A*r)
    (h₂ : ‖z-y-r^2 • v true‖ ≤ B*r^3 ∧ ‖z-y‖ ≤ B*r ∧ ∀ b, ‖w b-v b‖ ≤ B*r)
    (j : E) :
    Increment ((2:ℂ) • x - j) ((2:ℂ) • z - j) ((2:ℂ) • (u false + u true))
      ((2:ℂ) • (w false + w true)) r (10*(A+B)) := by
  have h0 := pow_nonneg hr 3
  have hz : ‖z-x‖ ≤ (A+B)*r := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub z y x,h₁.2.1,h₂.2.1]
  have hd : ‖z-x-r^2 • (u false+u true)‖ ≤ (2*A+B)*r^3 := by
    rw [show z-x-r^2 • (u false+u true) =
      ((z-y-r^2 • v true) + (y-x-r^2 • u false)) + r^2 • (v true-u true) by
        simp only [smul_add,smul_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add h₂.1 h₁.1)) le_rfl).trans ?_)
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left (h₁.2.2 true) (sq_nonneg r)]
  have he (b : Bool) : ‖u b-w b‖ ≤ (A+B)*r := by
    rw [norm_sub_rev]
    linarith only [norm_sub_le_norm_sub_add_norm_sub (w b) (v b) (u b),h₂.2.2 b,h₁.2.2 b]
  have hf : ‖z-x-r^2 • (w false+w true)‖ ≤ (4*A+3*B)*r^3 := by
    rw [show z-x-r^2 • (w false+w true) =
      (z-x-r^2 • (u false+u true)) + r^2 • ((u false-w false) + (u true-w true)) by
        simp only [smul_add,smul_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add hd le_rfl).trans ?_)
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (he false) (he true))) (sq_nonneg r)]
  have h₀ : (2:ℂ) • z - j - ((2:ℂ) • x - j) = (2:ℂ) • (z-x) := by
    rw [smul_sub]; abel
  have hA := mul_nonneg ha h0
  have hB := mul_nonneg hb h0
  constructor
  · rw [h₀,norm_smul,Complex.norm_ofNat]
    linarith only [hz,mul_nonneg ha hr,mul_nonneg hb hr]
  · rw [h₀,smul_comm (r^2),← smul_sub,norm_smul,Complex.norm_ofNat]
    linarith only [hd,hA,hB]
  rw [h₀,smul_comm (r^2),← smul_sub,norm_smul,Complex.norm_ofNat]
  linarith only [hf,hA,hB]

variable {X D : ℝ → E} {t : ℝ}

theorem of_increments (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc (0:ℝ) t, ∀ r ∈ Ioc (0:ℝ) 1,
      Increment (X s) (X (s+r^2)) (D s) (D (s+r^2)) r C) :
    HasDerivWithinAt X (D t) (Ici 0) t := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Tendsto (fun s : ℝ => C * Real.sqrt |s-t|) (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
    have hj : Continuous (fun s : ℝ => C * Real.sqrt |s-t|) := by fun_prop
    simpa only [sub_self,abs_zero,Real.sqrt_zero,mul_zero] using
      (hj.continuousWithinAt (s:=Ici 0 \ {t}) (x:=t)).tendsto
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hc
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t (by norm_num : (0:ℝ) < 1))]
    with s hs hst
  have he : s ≠ t := hs.2
  have hu : |s-t| ≤ 1 := by simpa only [Real.dist_eq] using (Metric.mem_ball.mp hst).le
  let r := Real.sqrt |s-t|
  have hr : r ∈ Ioc (0:ℝ) 1 := ⟨Real.sqrt_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr he)),
    Real.sqrt_le_one.mpr hu⟩
  have hr₂ : r^2 = |s-t| := Real.sq_sqrt (abs_nonneg _)
  have hq : ‖X s-X t-(s-t) • D t‖ ≤ C*r^3 := by
    rcases he.lt_or_gt with hlt|hgt
    · have hj : s+r^2=t := by rw [hr₂,abs_of_neg (sub_neg.mpr hlt)]; ring
      have hb := (h s ⟨hs.1,hlt.le⟩ r hr).terminal
      rw [hj,hr₂,abs_of_neg (sub_neg.mpr hlt),neg_smul] at hb
      rw [← norm_neg,neg_sub,sub_sub_eq_add_sub,add_sub_assoc]
      simpa only [neg_neg,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hb
    have hj : t+r^2=s := by rw [hr₂,abs_of_pos (sub_pos.mpr hgt)]; ring
    have hb := (h t ⟨ht,le_rfl⟩ r hr).initial
    rwa [hj,hr₂,abs_of_pos (sub_pos.mpr hgt)] at hb
  have hs₀ := sub_ne_zero.mpr he
  rw [slope_def_module,← inv_smul_smul₀ hs₀ (D t),← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_inv,← hr₂,inv_mul_le_iff₀ (sq_pos_of_pos hr.1)]
  exact hq.trans_eq (by rw [Real.sqrt_sq hr.1.le]; ring)

end Kpz.Profile.UniformColour.Certificate.Square.Time
