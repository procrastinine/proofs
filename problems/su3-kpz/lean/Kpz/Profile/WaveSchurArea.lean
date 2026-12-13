module

public import Kpz.Profile.WaveSchurLax
public import Kpz.Profile.WaveSchurRemainders

/-!
# Tightness of the variance and convergence of its two primitives
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Ray

open Zoom
variable {ι : Type*} {A : Zoom ι} {y : ℝ} (B : Ray A y)


open Mesh

lemma scaled_center (M : Mesh) (t : ℝ) :
    M.center t = (M.tilt t * dslope sinh 0 t)^2 := by
  have he := sub_smul_dslope sinh 0 t
  rw [sub_zero,smul_eq_mul,sinh_zero,sub_zero] at he
  have hh := M.pos
  rw [Mesh.center,perimeter_eq,tilt, div_mul_eq_mul_div,mul_assoc,he,sinh_eq,neg_mul,exp_neg,exp_neg,
    two_mul t, exp_add]
  have hh' := M.balance
  have hp := exp_pos t
  field_simp
  linear_combination ((exp t)^2-1)^2 * hh'

lemma center_limit :
    Tendsto (fun i => (A.grid i).center (B.t i)) A.U (𝓝 (y^2)) := by
  have hp := hasDerivAt_sinh 0
  have hd := (continuousAt_dslope_same.mpr hp.differentiableAt).tendsto.comp B.shrinks
  rw [dslope_same,hp.deriv,cosh_zero] at hd
  have he := (B.limit.mul hd).pow 2
  rw [mul_one] at he
  exact he.congr' (.of_forall fun i => (scaled_center _ _).symm)

def a := limUnder (A.U : Filter ι) (fun i => (A.grid i).area (B.t i))

lemma area_nonneg (M : Mesh) (t : ℝ) : 0 ≤ M.area t := by
  obtain ⟨hp,_,_,_,hv⟩ := probability M.length_pos.le t
  have hb : 0 ≤ spread M.L t := by
    rw [← hv.tsum_eq]
    exact tsum_nonneg (fun i => mul_nonneg (sq_nonneg _) (hp i))
  unfold area
  positivity

theorem area_limit :
    Tendsto (fun i => (A.grid i).area (B.t i)) A.U (𝓝 B.a) := by
  refine Zoom.exists_limit (B:=8*tailCost (cap y)+2*exp 9*exp 2) ?_
  have ht := A.atSite_track 1
  filter_upwards [ht.eventually_const_lt zero_lt_one,ht.eventually_lt_const (by norm_num : (1:ℝ)<2),
    B.eventually_bounded] with i hi hj hbound
  have h₁ := (A.grid i).second_right hbound hi.le
  have h₂ := (A.grid i).second_left (B.t i) (A.atSite 1 i)
  have h₃ := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr hi.le))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (cost_positive (cap y)).le)
  have h₄ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hj.le)
    (show 0 ≤ 2*exp 9 by positivity)
  rw [abs_of_nonneg (area_nonneg _ _)]
  rw [deficit] at h₁
  linarith only [h₁,h₂,h₃,h₄,sq_nonneg ((A.grid i).s (A.atSite 1 i)-(A.grid i).center (B.t i))]

def primitive := A.profile (fun i => (A.grid i).first (B.t i))

def height := A.profile (fun i => (A.grid i).second (B.t i))

lemma first_derivative :
    A.Shows (A.derivative (fun i => (A.grid i).first (B.t i))) (fun x => B.U x*B.V x) := by
  apply B.cdf_limit.congr _ (fun x => rfl)
  intro i k
  dsimp only [derivative]
  rw [first_step,add_sub_cancel_left,mul_div_cancel_left₀ _ (A.grid i).pos.ne']

lemma primitive_limit : A.Shows (fun i => (A.grid i).first (B.t i)) B.primitive := by
  refine Zoom.compact ?_ B.first_derivative.bound
  intro x
  refine ⟨exp 9 * exp (|x|+1), fun n hn => ?_⟩
  filter_upwards [hn.bound] with i hi
  rw [abs_of_nonneg ((A.grid i).first_pos _ _)]
  exact ((A.grid i).first_left _ _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ((le_abs_self _).trans hi.le)) (exp_pos _).le)

lemma second_derivative :
    A.Shows (A.derivative (fun i => (A.grid i).second (B.t i))) B.primitive := by
  intro x n hn
  have h := ((B.primitive_limit x n hn).add (B.primitive_limit x _ hn.next)).div_const 2
  rw [add_self_div_two] at h
  apply h.congr'
  refine .of_forall fun i => ?_
  dsimp only [derivative]
  rw [second_step,add_sub_cancel_left,mul_div_cancel_left₀ _ (A.grid i).pos.ne']

lemma height_limit : A.Shows (fun i => (A.grid i).second (B.t i)) B.height := by
  refine Zoom.compact ?_ B.second_derivative.bound
  intro x
  refine ⟨2*exp 9 * exp (|x|+1), fun n hn => ?_⟩
  filter_upwards [hn.bound] with i hi
  rw [abs_of_nonneg ((A.grid i).second_pos _ _)]
  exact ((A.grid i).second_left _ _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ((le_abs_self _).trans hi.le)) (by positivity))

end Ray

end Kpz.Profile.Schur
