module

public import Kpz.Profile.WaveSchurDifference
public import Kpz.Profile.WaveSchurSlopes

/-!
# The continuous Painlevé equation for every subsequential limit
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Zoom

variable {ι : Type*} {A : Zoom ι} {x y : ℝ}
  {n m : ι → ℕ} {f g : ι → ℕ → ℝ} {F G : ℝ → ℝ}


open Mesh

variable (A)

def Q := A.profile (fun i => (A.grid i).q)

def D := A.profile (fun i => (A.grid i).v)

lemma bounded_q : A.Bounded (fun i => (A.grid i).q) := by
  intro x
  refine ⟨roof (|x|+1),fun n hn => ?_⟩
  filter_upwards [hn.bound] with i hi
  rw [abs_of_pos ((A.grid i).positive _)]
  exact (A.grid i).q_bound hi.le

lemma bounded_v : A.Bounded (fun i => (A.grid i).v) := by
  intro x
  let R := |x| + 3
  refine ⟨roof R + 2*cost R,fun n hn => ?_⟩
  have ht := A.fine.mul_const (roof R)
  rw [zero_mul] at ht
  filter_upwards [hn.bound,ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i hi he
  exact (A.grid i).slope_bound (by unfold R; linarith only [hi]) he.le

lemma bounded_dv : A.Bounded (A.derivative (fun i => (A.grid i).v)) := by
  intro x
  let R := |x| + 1
  refine ⟨cost R,fun n hn => ?_⟩
  have ht := A.fine.mul_const (roof R)
  rw [zero_mul] at ht
  filter_upwards [hn.next.bound,ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i hi he
  exact (A.grid i).accel hi.le he.le

theorem limits_q : A.Shows (fun i => (A.grid i).q) A.Q :=
  compact A.bounded_q A.bounded_v

theorem limits_v : A.Shows (fun i => (A.grid i).v) A.D :=
  compact A.bounded_v A.bounded_dv

theorem limits_dv : A.Shows (A.derivative (fun i => (A.grid i).v))
    (fun x => x*A.Q x + 2*A.Q x^3) := by
  intro x n hn
  have hs := hn.next
  have hq := A.limits_q _ _ hs
  have hd := (A.fine.mul hq).pow 2
  have ht := ((hs.mul hq).add ((hq.pow 3).const_mul 2)).div
    (tendsto_const_nhds (x:=(1:ℝ)) |>.sub hd) (by norm_num)
  simp only [zero_mul, zero_pow (by decide : 2 ≠ 0),sub_zero,div_one] at ht
  apply ht.congr'
  refine .of_forall fun i => ?_
  dsimp only [Zoom.derivative]
  rw [step_v,add_sub_cancel_left,div_right_comm,mul_div_cancel_left₀ _
    (A.grid i).pos.ne']
  rfl

theorem first (x : ℝ) : HasDerivAt A.Q (A.D x) x :=
  differentiates A.limits_q A.limits_v x

theorem second (x : ℝ) : HasDerivAt A.D (x*A.Q x + 2*A.Q x^3) x :=
  differentiates A.limits_v A.limits_dv x

lemma nonneg (x : ℝ) : 0 ≤ A.Q x :=
  ge_of_tendsto (A.limits_q _ _ (A.atSite_track x))
    (.of_forall fun i => ((A.grid i).positive _).le)

lemma decreasing : Antitone A.Q := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hx := A.atSite_track x
  have hy := A.atSite_track y
  apply le_of_tendsto_of_tendsto (A.limits_q _ _ hy) (A.limits_q _ _ hx)
  obtain ⟨z,hz,hz'⟩ := exists_between hxy
  filter_upwards [hx.eventually_lt_const hz, hy.eventually_const_lt hz'] with i hl hr
  have hi := hl.trans hr
  exact ((A.grid i).decreases ((A.grid i).increases.lt_iff_lt.mp hi)).le

lemma left {x : ℝ} (hx : x < -8) : 1 ≤ A.Q x := by
  have ht := A.atSite_track x
  apply ge_of_tendsto (A.limits_q _ _ ht)
  filter_upwards [ht.eventually_lt_const hx] with i hi
  exact (A.grid i).lower hi.le

end Zoom

end Kpz.Profile.Schur

