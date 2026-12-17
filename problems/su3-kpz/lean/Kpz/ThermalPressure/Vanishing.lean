import Kpz.ThermalPressure.Real
import Kpz.ThermalState.FusionTable

/-!
# Uniform decay of the centred fusion odds
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion

variable {k : ℕ} {Z : ℝ → Family k} {J : ℝ → ℂ} {t : ℝ}

lemma ExpansionAlong.vanishes (h : ExpansionAlong Z J t) (a : Jet.Plane k) :
    Tendsto (fun x : ℕ × ℝ => Z t (a,x.1) x.2) widths (𝓝 1) := by
  obtain ⟨K,L,hk,h₀⟩ := h.value
  have hw : Tendsto Prod.fst widths atTop := tendsto_comap
  have hs : Tendsto (fun x : ℕ × ℝ => scale (a,x.1) x.2) widths atTop :=
    tendsto_atTop_mono (fun x => width_scale (a,x.1) x.2) (width_limit.comp hw)
  have hm := (hs.inv_tendsto_atTop.pow 2).const_mul (K+‖J t‖*(64*(1+k)))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at hm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hm
  filter_upwards [hs.eventually (eventually_ge_atTop L)] with x hx
  let i := (a,x.1)
  let w := (x.2:ℂ)
  have hi := width_pos i
  have hu := scale_one i w
  have hz := zero_lt_one.trans_le hu
  have hb : K * width i^2 / scale i w^5 ≤ K * (scale i w)⁻¹ ^ 2 := by
    rw [mul_div_assoc,←magnitude_square i w]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (sq_nonneg _)
      (inv_le_one_of_one_le₀ hu)).trans (pow_le_pow_left₀
      (magnitude_pos i w).le (magnitude_le i w) 2)) hk
  have he := norm_le_norm_sub_add (Z t i w - 1) (J t * leading i w)
  rw [norm_mul] at he
  refine he.trans ((add_le_add ((h₀ i w (inside_real _) hx).trans hb)
    (mul_le_mul_of_nonneg_left (leading_bound i (inside_real _)) (norm_nonneg _))).trans_eq ?_)
  change _ = (K + ‖J t‖ * (64 * (1+k))) * (scale i w)⁻¹ ^ 2
  ring

lemma ExpansionAlong.small (h : ExpansionAlong Z J t) : Small (logarithm (Z t)) := by
  intro a
  have hd := (Complex.continuous_re.continuousAt.tendsto.comp (h.vanishes a))
  simpa only [Complex.one_re,Real.log_one,logarithm,Function.comp_def] using hd.log (by simp)

lemma small_horizontal {F : Field k} (h : Small F) : Small (horizontal F) := by
  intro a
  have hw : Tendsto Prod.fst widths atTop := tendsto_comap
  have hp : Tendsto (fun x : ℕ × ℝ => (x.1+1,x.2)) widths widths :=
    tendsto_comap_iff.mpr ((tendsto_add_atTop_nat 1).comp hw)
  have hn : Tendsto (fun x : ℕ × ℝ => (x.1-1,x.2)) widths widths :=
    tendsto_comap_iff.mpr ((tendsto_sub_atTop_nat 1).comp hw)
  have ht := ((h a).comp hp).add ((h a).comp hn)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [hw.eventually (eventually_ge_atTop 1)] with x hx
  have hs : 1 ≤ x.1 := hx
  have hne : (a,x.1+1) ≠ (a,x.1-1) := by simp; omega
  simp [horizontal,H,Nat.ne_of_gt hs,hne]

lemma small_vertical {F : Field k} (h : Small F) : Small (vertical F) := by
  intro a
  let S := Finset.univ.filter fun b : Jet.Plane k =>
    b.val + 1 = a.val ∨ a.val + 1 = b.val
  have ht := tendsto_finsetSum S fun b _ => h b
  simp only [Finset.sum_const_zero] at ht
  apply ht.congr
  intro x
  unfold vertical V
  rw [Finset.sum_image]
  exact fun b _ c _ he => congrArg Prod.fst he

lemma ExpansionAlong.odds (h : ExpansionAlong Z J t) {B : Field k}
    (hb : Small B) : Small (tilt (logarithm (Z t)) B) := by
  intro a
  have ht := ((small_vertical h.small a).sub (small_horizontal h.small a)).add (hb a)
  rw [sub_zero,zero_add] at ht
  exact ht

open Kpz.ThermalHierarchy in
theorem ExpansionAlong.strict (h : ExpansionAlong Z J t)
    (hz : Fusion.Regular Z) {site : RowIndex k} {T : AtomTable} {N : ℕ → ℂ → ℂ}
    (hm : SourceModel site T N) {a c : Flows} (hc : c ≠ 0)
    (he : ∀ s, Equation (Z s) (Fusion.source (siteSource site T N) (a+s • c))) :
    0 < (deriv (deriv J) t).re := by
  obtain ⟨G,hg⟩ := hm.pole
  exact strict_flow hg hc hz he t (h.odds (hm.small _)) (h.hessian hz site)

end Kpz.ThermalPressure
