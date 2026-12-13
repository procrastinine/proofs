import Kpz.Headline.TraceRows
import Kpz.Profile.ScatterAllHeights
import Kpz.Profile.ScatterChargeVariance
import Kpz.Profile.ScatterOpticalRectangle

/-!
# The norm of a forward product

For a single list the exact finite trace splits into the sum of the
individual charge variances. Taking the large-width limit determines
the cost on the classical cut without a separate integration over
Grassmannians.
-/

noncomputable section

open Real Matrix MeasureTheory Filter
open scoped Topology

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.Optical Kpz.Profile.UniformColour Kpz.Rows.Gate

variable {d m : ℕ} [NeZero d] {a : Fin m → ℕ} {r : Fin m → RowLabel}
  {Q : Matrix (Fin d) (Fin d) ℂ} {L : List (Fin m)}

lemma rounded_row_variance (j : ℕ) (r : RowLabel) :
    Tendsto (fun N => rowVariance d j (width N r)/N^2) atTop
      (𝓝 (varianceRatio d j * r.r^2)) := by
  have hw : Tendsto (fun N => (width N r:ℝ)/N) atTop (𝓝 r.r) := by
    simpa only [width,mul_comm _ r.r] using tendsto_nat_floor_mul_div_atTop r.positive.le
  have hc := (tendsto_const_nhds (x := (d:ℝ))).div_atTop
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have ht := (hw.mul (hc.add hw)).const_mul (varianceRatio d j)
  rw [zero_add,← sq] at ht
  refine ht.congr' (.of_forall fun N => ?_)
  dsimp only [id]
  rw [rowVariance_factor]
  ring

theorem rounded_list_variance (ha : ∀ i, a i ≤ d) (hd : 2 ≤ d)
    (ht : trace Q = 0) (hq : (trace (Q*Q)).re = d) (hl : L.Nodup) :
    Tendsto (fun N => (tauA (exteriorCharge ha r N Q L * exteriorCharge ha r N Q L)).re/N^2)
      atTop (𝓝 ((L.map fun i => varianceRatio d (a i)*(r i).r^2).sum)) := by
  simp_rw [fun N => exteriorCharge_square ha r N hd ht hl]
  clear hl
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,Complex.add_re,Complex.re_ofReal_mul,hq,add_div]
    exact (rounded_row_variance (d := d) (a i) (r i)).add ih

theorem planeCost_forward (ha : ∀ i, a i ≤ d) (hd : 2 ≤ d)
    (hh : Q.IsHermitian) (ht : trace Q = 0) (hq : (trace (Q*Q)).re = d)
    (hl : L.Nodup) (hr : Function.Injective fun i => (r i).v)
    (hw : ∀ i, (r i).r ≤ 1) :
    2*planeCost a Q L [] r = (L.map fun i => varianceRatio d (a i)*(r i).r^2).sum := by
  obtain ⟨R,hg⟩ := fixed_geometry hr hw
  apply tendsto_nhds_unique _ (rounded_list_variance (r := r) ha hd ht hq hl)
  apply tendsto_of_power_rate (C := 2*costConstant Q*(1+(m:ℝ))^14*R^15)
    (by norm_num : (0:ℝ)<1/6)
  filter_upwards [hg] with N hN
  have hn : (L++[]).Nodup := by simpa using hl
  have hs := hN.separated hn
  have hb := exterior_cost ha hN hn (orderPlanes_spec a L [] hs) hh ht
  have he : exteriorCharge ha r N Q [] = 0 := by simp [exteriorCharge]
  rw [traceCost,scale_self,he,smul_zero,mul_zero,mul_zero] at hb
  simp only [tauA,trace_zero,mul_zero,Complex.zero_re,add_zero,sub_zero,Fintype.card_fin] at hb
  rw [planeCost_eq a Q L [] hs,← neg_div]
  unfold tauA
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb.1,hb.2]

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
    {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

theorem Isometry.forward (h : Isometry D F Q) (hu : ∀ y i z, ‖F y i z‖ = 1)
    (hd : 2 ≤ d) (hh : Q.IsHermitian) (ht : trace Q = 0) (hq : (trace (Q*Q)).re = d)
    (a : Fin m → Fin (d-1)) (hl : L.Nodup) (hr : Function.Injective fun i => (r i).v)
    (hw : ∀ i, (r i).r ≤ 1) :
    let f := fun y => ‖1-side F a r L y‖^2
    Integrable f D.ν ∧ (∫ y, f y ∂D.ν) =
      (L.map fun i => varianceRatio d (height (a i))*(r i).r^2).sum := by
  intro f
  have hn : (L++[]).Nodup := by simpa using hl
  have hv : distance F a r L [] = f := by
    funext y
    rw [distance_side hu a r hn]
    exact congrArg (· ^ 2) (norm_sub_rev _ _)
  have he := h m a r L [] hn hr hw
  rw [hv,planeCost_forward (a := height ∘ a) (fun i => (height_lt (a i)).le) hd hh ht hq hl hr hw] at he
  exact he

end Kpz.Headline.Static
