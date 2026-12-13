module

public import Kpz.Profile.WavePainleveErrors

/-!
# A two-endpoint stability estimate for the real Lax equations

The quadratic expressions u² − v² and uv both increase in the
homogeneous system. Thus the data v at the left and u at the right
control both unknowns throughout the interval. The same estimate
works at spatial argument zero.
-/

@[expose] public section

noncomputable section

open Set Real

namespace Kpz.Profile.Painleve

private lemma quadratic {u v du dv q y M e : ℝ}
    (hq : 0 ≤ q) (hy : 0 ≤ y) (hm : |u| + |v| ≤ M)
    (hu : |du - (y*u/2 + q*v)| ≤ e) (hv : |dv - (q*u - y*v/2)| ≤ e) :
    -(4*(M*e)) ≤ du*u + u*du - (dv*v + v*dv) ∧ -(2*(M*e)) ≤ du*v + u*dv := by
  have h₁ : |u| ≤ M := by linarith only [hm,abs_nonneg v]
  have h₂ : |v| ≤ M := by linarith only [hm,abs_nonneg u]
  constructor
  · linarith only [(abs_le.mp (prod_bound h₁ hu)).1,(abs_le.mp (prod_bound h₂ hv)).2,
      mul_nonneg hy (sq_nonneg u),mul_nonneg hy (sq_nonneg v)]
  linarith only [(abs_le.mp (prod_bound h₂ hu)).1,(abs_le.mp (prod_bound h₁ hv)).1,
    mul_nonneg hq (sq_nonneg u),mul_nonneg hq (sq_nonneg v)]

private lemma from_quadratic {u v e r : ℝ}
    (hw : |u^2-v^2| ≤ e) (hz : |u*v| ≤ r) : (|u|+|v|)^2 ≤ e + 4*r := by
  rw [abs_mul] at hz
  rcases le_total |u| |v| with h|h
  · linarith only [(abs_le.mp hw).1,hz,sq_abs u,sq_abs v,
      mul_le_mul_of_nonneg_left h (abs_nonneg u)]
  linarith only [(abs_le.mp hw).2,hz,sq_abs u,sq_abs v,
    mul_le_mul_of_nonneg_left h (abs_nonneg v)]

theorem energy {u v du dv q : ℝ → ℝ} {y e s : ℝ} (hu : Smooth u du) (hv : Smooth v dv)
    (hq : ∀ z, 0 ≤ q z) (hy : 0 ≤ y) (he : 0 ≤ e) (hr : u 36 = 0) (hl : |v (-52)| ≤ e)
    (hf : ∀ z ∈ window, |du z - (y*u z/2 + q z*v z)| ≤ e)
    (hg : ∀ z ∈ window, |dv z - (q z*u z - y*v z/2)| ≤ e)
    (hs : s ∈ window) : |u s| + |v s| ≤ 1100*e := by
  let L := fun x => |u x| + |v x|
  have hc : ContinuousOn L window := hu.continuous.abs.add hv.continuous.abs
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hs⟩ hc
  let M := L t
  have ht₀ : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hm₀ : 0 ≤ M*e := mul_nonneg ht₀ he
  have hb (x : ℝ) (hx : x ∈ window) :=
    quadratic (hq x) hy (show |u x| + |v x| ≤ M from hm hx) (hf x hx) (hg x hx)
  have hw {a b : ℝ} := ((hu.mul hu).sub (hv.mul hv)).rate (a:=a) (b:=b) (by positivity : 0 ≤ 4*(M*e))
    (fun z hz => (hb z hz).1)
  have hz {a b : ℝ} := (hu.mul hv).rate (a:=a) (b:=b) (by positivity : 0 ≤ 2*(M*e)) (fun z hz => (hb z hz).2)
  have hw₁ := hw start ht ht.1
  have hw₂ := hw ht stop ht.2
  have hz₁ := hz start ht ht.1
  have hz₂ := hz ht stop ht.2
  rw [hr] at hw₂ hz₂
  have hui : |u (-52)| ≤ M := by
    have hmi : |u (-52)| + |v (-52)| ≤ M := hm start
    linarith only [hmi,abs_nonneg (v (-52))]
  have hwi : |u t^2-v t^2| ≤ e^2 + 352*(M*e) := by
    apply abs_le.mpr
    exact ⟨by linarith only [hw₁,sq_bound hl,sq_nonneg (u (-52))],
      by linarith only [hw₂,sq_nonneg (v 36),sq_nonneg e]⟩
  have hzi : |u t*v t| ≤ 177*(M*e) := by
    apply abs_le.mpr
    exact ⟨by linarith only [hz₁,(abs_le.mp (prod_bound hui hl)).1],
      by linarith only [hz₂,hm₀]⟩
  have ht' : M^2 ≤ e^2 + 352*(M*e) + 4*(177*(M*e)) := from_quadratic hwi hzi
  apply le_trans (show |u s| + |v s| ≤ M from hm hs)
  by_contra! hbig
  linarith only [ht',mul_pos (sub_pos.mpr hbig)
    (lt_of_le_of_lt (by positivity : 0 ≤ 1100*e) hbig),
    mul_le_mul_of_nonneg_right hbig.le he,sq_nonneg e]

end Kpz.Profile.Painleve
