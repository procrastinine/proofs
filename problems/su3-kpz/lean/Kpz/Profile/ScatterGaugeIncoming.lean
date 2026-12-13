import Kpz.Profile.ScatterGaugeResidual

/-!
# Width change on the incoming labels

The quotient of the transported squared width and the initial one
depends only on the real denominator of the Möbius map. Its divided
difference admits a linear majorant in rapidity on the full initial
support, including the discarded tail.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

namespace Shear

variable {h B : ℝ} {p : Place}

def incoming (ε s : ℝ) (p : Place) :=
  ((retained ε).indicator (fun q => (den (s*ε) q^2)⁻¹) p-1)/ε

lemma incoming_eq (he : 0 < ε) (hp : p ∈ upper) (hr : p ∈ retained ε) (s : ℝ) :
    incoming ε s p =
      ((-2*s*p.2-s^2*ε*square p)*(1+den (s*ε) p)) / den (s*ε) p^2 := by
  have hd := den_pos (s*ε) hp
  rw [incoming,Set.indicator_of_mem hr]
  field_simp
  rw [den_eq]
  ring

lemma incoming_limit (s : ℝ) (hp : p ∈ upper) :
    Tendsto (fun ε => incoming ε s p) (𝓝[>] 0) (𝓝 (-4*s*p.2)) := by
  let f := fun ε => ((-2*s*p.2-s^2*ε*square p)*(1+den (s*ε) p)) / den (s*ε) p^2
  have hd : den (s*0) p = 1 := by simp [den]
  have hf : ContinuousAt f 0 := by
    have hc : Continuous (fun ε => den (s*ε) p) := by unfold den;fun_prop
    have hc' : Continuous (fun ε : ℝ => -2*s*p.2 - s^2*ε*square p) := by fun_prop
    exact (hc'.continuousAt.mul ((continuousAt_const (y := (1:ℝ))).add hc.continuousAt)).div
      (hc.continuousAt.pow 2) (pow_ne_zero 2 (hd.trans_ne one_ne_zero))
  have h₀ : f 0 = -4*s*p.2 := by simp only [f,hd];ring
  rw [←h₀]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hv : Tendsto (fun ε : ℝ => |ε*p.2|) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => |ε*p.2|) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin,hv.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/32))] with ε he hr
  exact (incoming_eq he hp (le_of_lt hr) s).symm

lemma incoming_bound (he : 0 < ε) (hε : ε ≤ 1/128) (hs : |s| ≤ 1) (hp : p ∈ core) :
    |incoming ε s p| ≤ 48*(1+|p.2|) := by
  by_cases hr : p ∈ retained ε
  · have hd := scale_bound he hs hp (by linarith : ε ≤ 1/32) le_rfl hr
    have ht : |ε*p.2| ≤ 1/32 := hr
    rw [abs_mul,abs_of_pos he] at ht
    have hsq : 0 ≤ square p := by unfold square; positivity
    have h₁ : ε*square p ≤ |p.2| + 1 := by
      have hz : p.1^2 ≤ 4 := by nlinarith [show 1 ≤ p.1 from hp.1,show p.1 ≤ 2 from hp.2]
      have hv : ε*p.2^2 ≤ |p.2| := by
        rw [← sq_abs,sq,←mul_assoc]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      unfold square
      linarith only [hv,hε,mul_le_mul_of_nonneg_left hz he.le]
    have h₂ : |-2*s*p.2-s^2*ε*square p| ≤ 4*(1+|p.2|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_nonneg (by positivity : 0 ≤ s^2*ε*square p),mul_assoc (s^2)]
      have hs' : s^2 ≤ 1 := by simpa only [sq_abs,one_pow] using
        (pow_le_pow_left₀ (abs_nonneg s) hs 2)
      linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg p.2),
        mul_le_of_le_one_left (mul_nonneg he.le hsq) hs',h₁,abs_nonneg p.2]
    rw [incoming_eq he (core_upper hp) hr,abs_div,abs_mul,
      abs_of_nonneg (sq_nonneg (den (s*ε) p)),abs_of_pos (by linarith [hd.1] : 0 < 1+den (s*ε) p),
      div_le_iff₀ (sq_pos_of_pos (by linarith [hd.1]))]
    refine (mul_le_mul h₂ (by linarith [hd.2] : 1+den (s*ε) p ≤ 3)
      (by linarith [hd.1]) (by positivity)).trans ?_
    have hz := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hd.1 2
    linarith only [mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 1+|p.2|)]
  rw [incoming,Set.indicator_of_notMem hr,zero_sub,abs_div,abs_neg,abs_one,abs_of_pos he,
    div_le_iff₀ he]
  have ht : 1/32 < |ε*p.2| := lt_of_not_ge hr
  rw [abs_mul,abs_of_pos he] at ht
  linarith

end Shear
end Kpz.Profile.Gauge
