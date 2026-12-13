import Kpz.Profile.ScatterOpticalSmooth
import Kpz.Profile.ScatterOpticalJointLimit
import Kpz.Profile.ScatterOpticalVariance

/-!
# A two-parameter lower bound for the profile at the origin

First take momentum to zero with a fixed row. The width s can now
grow with rapidity r s, while the smoothing frequency is (A/s)³.
The full row variance in the quadratic cost survives this limit.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Kpz.Profile
open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

namespace Optical

lemma scaled_rectangle (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {a s : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ d) (hs : 1 ≤ s) {A : ℝ} (hA : 0 < A) (r : ℝ) :
    let g := rowVariance d a s/(s:ℝ)^2
    let w := rowDenom a s (r*(s:ℝ))/(s:ℝ)^2
    let v := (A/(s:ℝ))^3
    2*r*A*g/w - A^4*g*(w-(1/(s:ℝ)^2+g)/2) ≤ v^(1/3:ℝ)*smoothCurrent (Ik q 0) v := by
  intro g w v
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu : 0 < A/(s:ℝ) := by positivity
  have hv : 0 < v := pow_pos hu 3
  have he : v^(1/3:ℝ) = A/(s:ℝ) := by
    unfold v
    rw [← Real.rpow_natCast_mul hu.le]
    norm_num
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (optimized_rectangle hd hH h0 ht ha₁ ha hs
    (r*(s:ℝ)) hv) hu.le)
  have hW := zero_lt_one.trans_le (rowDenom_ge ha₁ hs (r*(s:ℝ)))
  unfold v g w
  apply le_of_eq
  field_simp

lemma scaled_row (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {s : ℕ} (hs : 1 ≤ s) {A : ℝ} (ha : 0 < A) (r : ℝ) :
    let g := gam d s/(s:ℝ)^2
    let w := Wu s (r*(s:ℝ))/(s:ℝ)^2
    let v := (A/(s:ℝ))^3
    2*r*A*g/w - A^4*g*(w-(1/(s:ℝ)^2+g)/2) ≤ v^(1/3:ℝ)*smoothCurrent (Ik q 0) v := by
  simpa only [rowDenom_one,rowVariance_one hd] using
    scaled_rectangle hd hH h0 ht le_rfl (show 1 ≤ d by omega) hs ha r

end Optical

namespace StrongLimit

theorem smooth_limit (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    Tendsto (fun v : ℝ => v^(1/3:ℝ)*smoothCurrent (Ik q 0) v) (𝓝[>] 0)
      (𝓝 (Optical.normalizer*G 0)) := by
  obtain ⟨c,C,hc,hC,he⟩ := h.smooth_rate hd hH h0 ht
  have hv : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun v : ℝ => C*v^c) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    rw [Real.norm_eq_abs]
    exact he v hv
  simpa using (Optical.power_small hv hc).const_mul C

/-- The lower bound at arbitrary rectangular height. Both parameters
can be varied independently, including either sign of the rapidity. -/
theorem zero_rectangle (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) {a : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ d)
    (r : ℝ) {A : ℝ} (hA : 0 < A) :
    let c := Optical.varianceRatio d a
    let V := r^2+1/4
    c*(2*r*A/V-(V-c/2)*A^4)/Optical.normalizer ≤ G 0 := by
  intro c V
  have hv : 0 < V := by unfold V; positivity
  have hw := Optical.tendsto_rowDenom a r
  have hg := Optical.tendsto_rowVariance d a
  have hi : Tendsto (fun s : ℕ => 1/(s:ℝ)^2) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hL := ((hg.const_mul (2*r*A)).div hw hv.ne').sub
    ((hg.const_mul (A^4)).mul (hw.sub ((hi.add hg).div_const 2)))
  have hR := (h.smooth_limit hd hH h0 ht).comp (Optical.tendsto_scaled_power hA
    (by decide : (3:ℕ) ≠ 0))
  have he := le_of_tendsto_of_tendsto hL hR
    ((eventually_ge_atTop (1:ℕ)).mono fun s hs => Optical.scaled_rectangle hd hH h0 ht ha₁ ha hs hA r)
  change 2*r*A*c/V-A^4*c*(V-(0+c)/2) ≤ Optical.normalizer*G 0 at he
  rw [div_le_iff₀ Optical.normalizer_pos]
  ring_nf at he ⊢
  exact he

/-- The optimized lower bound for the zero-momentum coefficient.
The constants r and A are free, independently of the site dimension. -/
theorem zero_optimized (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) {r A : ℝ} (_hr : 0 < r) (ha : 0 < A) :
    let m := (d:ℝ)+1
    let V := r^2+1/4
    (2*r*A/V-(V-1/(2*m))*A^4)/(m*Optical.normalizer) ≤ G 0 := by
  intro m V
  have he := h.zero_rectangle hd hH h0 ht le_rfl (show 1 ≤ d by omega) r ha
  dsimp only at he
  rw [Optical.varianceRatio_one hd] at he
  refine le_trans ?_ he
  apply le_of_eq
  unfold m V
  have hk := Optical.normalizer_pos
  field_simp

/-- A closed numerical lower bound of order one over the number of colours. -/
theorem zero_explicit (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) :
    (4*√2/3-3/8)/(((d:ℝ)+1)*Optical.normalizer) ≤ G 0 := by
  have hK := Optical.normalizer_pos
  have hb := h.zero_optimized hd hH h0 ht (by positivity : 0 < √2/4) zero_lt_one
  have hv : (√2/4)^2+1/4 = (3/8:ℝ) := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  dsimp only at hb
  rw [hv] at hb
  refine le_trans ?_ hb
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [one_div_pos.mpr (show 0 < 2*((d:ℝ)+1) by positivity)]

end StrongLimit
end Kpz.Profile
