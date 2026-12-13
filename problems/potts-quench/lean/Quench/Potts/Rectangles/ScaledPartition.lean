module

public import Quench.Potts.Rectangles.TorusComparison

/-!
# Quantum partition sums at constant aspect ratio
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

variable {i j : ℕ}

/-- Exponential of minus the bulk-subtracted action on a spatial ring of n
sites, at inverse temperature a times its circumference in units of the speed. -/
def torusValue (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (l : ℝ) (n : ℕ) (a : ℝ) := ring C (bulkEnergy C) (a*n/velocity l) n

theorem heatSize_ge (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (hl : 0 ≤ l) (hl' : l < π/2) (n : ℕ) (t : ℝ) : 1 ≤ heatSize C l n t := by
  have h := (ringVacuum C n).heat_trace_limit.comp
    (tendsto_id.atTop_div_const (velocity_pos hl hl'))
  refine le_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop t] with u hu using heatSize_mono hl hl' n hu

namespace Calibrated
include D

theorem torus_ge (hn : 0 < n) (ha : 0 ≤ a) : 1 ≤ torusValue C l n a :=
  (heatSize_ge C D.ang D.acute n _).trans (D.heatSize_le hn (by positivity))

theorem torus_upper (h : BoundedHeat C l) (ha : 0 < a) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ n : ℕ, 0 < n → torusValue C l n a ≤ U := by
  obtain ⟨K,_,hK⟩ := h a ha
  refine ⟨max 1 (exp (a*penalty C)*K),le_max_left _ _,fun n hn => ?_⟩
  exact le_max_of_le_right ((D.partition_le (t := a*n) hn (by positivity) le_rfl).trans
    (mul_le_mul_of_nonneg_left (hK n (a*n) le_rfl) (exp_pos _).le))

theorem torus_bounded (h : BoundedHeat C l) (ha : 0 < a) :
    ∃ U : ℝ, ∀ n : ℕ, 0 < n → |torusValue C l n a| ≤ U := by
  obtain ⟨U,_,hu⟩ := D.torus_upper h ha
  exact ⟨U,fun n hn => by
    rw [abs_of_nonneg (zero_le_one.trans (D.torus_ge hn ha.le))]
    exact hu n hn⟩

theorem torus_sum (S : RowSpectrum C n) (a : ℝ) :
    torusValue C l n a = ∑ i, exp (-a*((n:ℝ)*(S.line i).rate P)) := by
  rw [torusValue,D.partition_sum S]
  refine sum_congr rfl fun _ _ => ?_
  rw [neg_mul,← mul_assoc]

end Calibrated

theorem times_atTop {i : ℕ} (hi : 0 < i) :
    Tendsto (fun k : ℕ => i*k) atTop atTop :=
  tendsto_atTop_mono (fun k => show k ≤ i*k by simpa using Nat.mul_le_mul_right k hi) tendsto_id

namespace TorusBound

variable (H : TorusBound C P)
include H D

theorem integer_approximation (hi : 0 < i) (hj : 0 < j) :
    Tendsto (fun k : ℕ => rectangleTrace C P (4*i*k) (4*j*k) (1/2) -
      torusValue C l (4*i*k) (j/(i:ℝ))) atTop (𝓝 0) := by
  let a := (j:ℝ)/(2*i)
  have ha : 0 < a := by unfold a;positivity
  obtain ⟨K,_,hK⟩ := H.approximate D ha ha
  have ht := times_atTop (show 0 < 4*i by positivity)
  have hz : Tendsto (fun k : ℕ => K/((4*i*k:ℕ):ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 2) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp ht))
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [ht.eventually hK] with k hk
  have hm : a*((4*i*k:ℕ):ℝ) = ((2*j*k:ℕ):ℝ) := by
    unfold a
    push_cast
    field_simp
    ring
  have hu := hk (by rw [show 4*i*k = 2*(2*i*k) by ring]; exact even_two_mul _)
    (2*j*k) (by rw [mul_assoc];exact even_two_mul _) hm.le hm.ge
  rw [show 2*(2*j*k) = 4*j*k by ring] at hu
  rw [Real.norm_eq_abs,torusValue,show j/(i:ℝ)*((4*i*k:ℕ):ℝ) = 2*((2*j*k:ℕ):ℝ) by
    push_cast;field_simp;ring]
  exact hu

theorem integer_exchange (hi : 0 < i) (hj : 0 < j) :
    Tendsto (fun k : ℕ => torusValue C l (4*i*k) (j/(i:ℝ)) -
      torusValue C l (4*j*k) (i/(j:ℝ))) atTop (𝓝 0) := by
  have h := (H.integer_approximation D hj hi).sub (H.integer_approximation D hi hj)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [rectangle_rotate C P (show 0 < 4*j*k by positivity) (show 0 < 4*i*k by positivity)]
  ring

end TorusBound

end Quench.Potts
end
