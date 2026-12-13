module

public import Quench.Potts.Rectangles.TiltAny

/-!
# Tilted exchange for arbitrary growing circumferences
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

variable (L : RowLine C (finRotate n)) (S : RowSpectrum C n) {w A : ℝ}

variable {ι : Type*} {f : Filter ι} {N M K : ι → ℕ} {ε : ℝ}

theorem aspect_halves (hn : Tendsto N f atTop) (hm : Tendsto M f atTop)
    (hr : Tendsto (fun i => (M i:ℝ)/N i) f (𝓝 A)) :
    ∃ K J : ι → ℕ, (∀ i, K i + J i = M i) ∧ Tendsto K f atTop ∧
      Tendsto (fun i => (K i:ℝ)/N i) f (𝓝 (A/2)) ∧
      Tendsto (fun i => (J i:ℝ)/N i) f (𝓝 (A/2)) := by
  let K i := M i/2
  let J i := M i-K i
  have he (i : ι) : K i + J i = M i := by unfold J K;omega
  refine ⟨K,J,he,?_,?_⟩
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hm.eventually (eventually_ge_atTop (2*k))] with i hi
    unfold K
    omega
  have hz : Tendsto (fun i => (1:ℝ)/N i) f (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hu := (hr.div_const 2).sub hz
  rw [sub_zero] at hu
  have hk : Tendsto (fun i => (K i:ℝ)/N i) f (𝓝 (A/2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu (hr.div_const 2) ?_ ?_
    · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
      have ht : (M i:ℝ) ≤ 2*K i + 1 := by exact_mod_cast (by unfold K;omega : M i ≤ 2*K i + 1)
      field_simp
      linarith
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    have ht : 2*(K i:ℝ) ≤ M i := by exact_mod_cast (by unfold K;omega : 2*K i ≤ M i)
    field_simp
    linarith
  refine ⟨hk,?_⟩
  have ht := hr.sub hk
  rw [show A - A/2 = A/2 by ring] at ht
  exact ht.congr fun i => by rw [← he,Nat.cast_add,add_div,add_sub_cancel_left]

namespace TorusBound
variable (H : TorusBound C P) (S : ∀ i, RowSpectrum C (N i))
include H D

theorem tilt_all (hn : Tendsto N f atTop) (hm : Tendsto M f atTop) (ha : 0 < A)
    (hr : Tendsto (fun i => (M i:ℝ)/N i) f (𝓝 A))
    (hw : |w| ≤ H.height) (hw' : |sinh (π*w)| ≤ 1/4) :
    Tendsto (fun i => rectangleTrace C P (N i) (M i) (obliquePoint w) -
      (S i).oblique P A w) f (𝓝 0) := by
  obtain ⟨K,J,heq,hk,hK,hJ⟩ := aspect_halves hn hm hr
  obtain ⟨U,hU,hu⟩ := H.tilt_any_upper D hw hn hk (half_pos ha) hK
  obtain ⟨V,hV,hv⟩ := D.oblique_upper (H.bounded_heat D) (half_pos ha)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hp : 0 < ε/2/(U+V) := by positivity
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hu,
    D.tilt_powers hn (half_pos ha) hK hw' hp,D.tilt_powers hn (half_pos ha) hJ hw' hp]
    with i hi hui hpi hpj
  rw [Real.dist_eq,sub_zero,← heq]
  refine lt_of_le_of_lt ((D.tilt_split (S i) hpi hpj).trans
    (mul_le_mul_of_nonneg_left (add_le_add hui (hv _ hi (S i) w hw')) hp.le)) ?_
  rw [div_mul_cancel₀ _ (by positivity)]
  exact half_lt_self he

theorem exchange_all (T : ∀ i, RowSpectrum C (M i)) (hn : Tendsto N f atTop)
    (hm : Tendsto M f atTop) (ha : 0 < A) (hr : Tendsto (fun i => (M i:ℝ)/N i) f (𝓝 A))
    (hw : |w| ≤ H.height) (hw' : |sinh (π*w)| ≤ 1/4) :
    Tendsto (fun i => (S i).oblique P A w - (T i).oblique P (1/A) (-w)) f (𝓝 0) := by
  have h := H.tilt_all D S hn hm ha hr hw hw'
  have hr' : Tendsto (fun i => (N i:ℝ)/M i) f (𝓝 (1/A)) := by
    simpa only [inv_div,one_div] using hr.inv₀ ha.ne'
  have ht := H.tilt_all D T hm hn (by positivity) hr'
    (show |-w| ≤ H.height by rwa [abs_neg]) (by simpa using hw')
  have hl := ht.sub h
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hm.eventually (eventually_gt_atTop 0)]
    with i hi hj
  rw [D.rectangle_even, rectangle_rotate C P hj hi]
  ring

end TorusBound

end Quench.Potts
end
