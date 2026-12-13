module

public import Kpz.Profile.WaveIncrementLift

/-!
# Lifting chord estimates along a segment of real rapidities

A chord estimate with a weight depending on the endpoints can
be used on every subinterval of the segment. The largest weight
on these subintervals is at most four times the initial one.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace Kpz.Profile.Cut.Angle


open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K s : ℝ} {H : Ω → ℝ → ℝ}

def between (u v t : ℝ) := (1-t)*v + t*u

lemma abs_between (u v : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |between u v t| ≤ |u|+|v| := by
  unfold between
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  nlinarith [mul_nonneg ht.1 (abs_nonneg v),
    mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg u)]

theorem segment_lift (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hm : ∀ t, Measurable fun z => H z t)
    (hc : ∀ z, Continuous (H z))
    (hb : ∀ u v, Integrable (fun z => ‖unit (H z u) - unit (H z v)‖^2) μ ∧
      (∫ z, ‖unit (H z u) - unit (H z v)‖^2 ∂μ) ≤ K*(s+|u|+|v|)^2*|u-v|^2)
    (u v : ℝ) :
    Integrable (fun z => (H z u - H z v)^2) μ ∧
      (∫ z, (H z u - H z v)^2 ∂μ) ≤ 4*K*(s+|u|+|v|)^2*|u-v|^2 := by
  have h₀ : between u v 0 = v := by simp [between]
  have h₁ : between u v 1 = u := by simp [between]
  let G (z : Ω) (t : ℝ) := H z (between u v t)
  have hm' : Measurable fun z => G z 1 - G z 0 := (hm _).sub (hm _)
  have hc' : ∀ᵐ z ∂μ, ContinuousOn (G z) (Icc 0 1) := .of_forall fun z =>
    ((hc z).comp (show Continuous (between u v) by unfold between; fun_prop)).continuousOn
  suffices h : Integrable (fun z => (G z 1 - G z 0)^2) μ ∧
      (∫ z, (G z 1 - G z 0)^2 ∂μ) ≤ 4*K*(s+|u|+|v|)^2*|u-v|^2 by
    simpa only [G,h₀,h₁] using h
  apply polygon_lift hm' hc'
  intro n j hj
  rw [Finset.mem_range] at hj
  let x := between u v (mesh 1 n (j+1))
  let y := between u v (mesh 1 n j)
  have hx : |x| ≤ |u|+|v| := abs_between _ _ (mesh_mem zero_lt_one hj)
  have hy : |y| ≤ |u|+|v| := abs_between _ _ (mesh_mem zero_lt_one hj.le)
  have he : x-y = (u-v)/((n:ℝ)+1) := by
    unfold x y between mesh
    rw [Nat.cast_succ]
    ring
  refine ⟨(hb x y).1,(hb x y).2.trans ?_⟩
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ) < n+1)]
  have h' : s+|x|+|y| ≤ 2*(s+|u|+|v|) := by linarith
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 2) hK)
    (sq_nonneg _)).trans_eq ?_
  rw [div_pow]
  ring

end Kpz.Profile.Cut.Angle
