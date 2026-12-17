import Kpz.ThermalPressure.RowScale
import Kpz.ThermalPressure.BandMoment

/-!
# Thermal row weights and their first and second differences
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

variable {P W X Y : Family d} {r p q : ℕ} {J : ℂ} {A : ℝ}

def g (W : Family d) (r : ℕ) := ThermalState.Fusion.realPart (normalizedWeight W r)
def h (P W : Family d) (r : ℕ) := ThermalState.Fusion.realPart ((1-P)*normalizedWeight W r)
def v (P W : Family d) (r : ℕ) := ThermalState.Fusion.realPart (P*normalizedWeight W r)

lemma weights_add (P W : Family d) (r : ℕ) (i : RowIndex d) (x : ℝ) :
    h P W r i x + v P W r i x = g W r i x := by
  simp only [g,h,v,ThermalState.Fusion.realPart,← Complex.add_re,← Pi.add_apply,sub_mul,one_mul,sub_add_cancel]

lemma drift_eq (P W : Family d) (r : ℕ) (i : RowIndex d) (x : ℝ) :
    drift (fun j => h P W r j x) (fun j => v P W r j x) i =
      regularDrift P W r i x := by
  rw [drift,weights_add]
  simp [regularDrift,greenDrift,g,h,v,ThermalState.Fusion.realPart,hor,ver,Complex.re_sum]

lemma price_mono {B : ℝ} (hle : A ≤ B) (J : ℂ) (i : RowIndex d) :
    price A J i ≤ price B J i := by
  have := width_pos i
  exact mul_le_mul_of_nonneg_right hle (by positivity)

lemma TwoScale.exists_le (hs : TwoScale p q J W) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ A' : ℝ, A ≤ A' → ∀ i (x : ℝ),
      ‖W i x‖ ≤ price A' J i * width i ^ p / (width i+|x|)^q := by
  obtain ⟨A,hA,ha⟩ := hs
  refine ⟨A,hA,fun A' hle i x => (ha i x).trans ?_⟩
  have := width_pos i
  simp only [scale,Complex.ofReal_re]
  gcongr
  exact price_mono hle J i

/-- The estimate keeps the coefficient J in all four instances. In
particular the first difference and the drift have the extra inverse
width when J vanishes. -/
structure Shape (P W : Family d) (r : ℕ) (J : ℂ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  main : ∀ i (x : ℝ),
    |g W r i x| ≤ price A J i * width i / (width i+|x|)^(4+r)
  along : ∀ i (x : ℝ),
    |h P W r i x| ≤ price A J i * width i / (width i+|x|)^(4+r)
  across : ∀ i (x : ℝ),
    |v P W r i x| ≤ price A J i / (width i*(width i+|x|)^(4+r))
  step : ∀ i (x : ℝ),
    |h P W r (nextRow i) x - h P W r i x| ≤ price A J i / (width i+|x|)^(4+r)
  regular : ∀ i (x : ℝ),
    |regularDrift P W r i x| ≤ price A J i * width i / (width i+|x|)^(6+r)

lemma weight_estimates (hw : WeightLaw P W r J) :
    TwoScale 1 (4+r) J (normalizedWeight W r) ∧
    TwoScale 1 (4+r) J ((1-P)*normalizedWeight W r) ∧
    TwoScale 0 (4+r) J (forward ((1-P)*normalizedWeight W r)) ∧
    TwoScale 1 (6+r) J (greenDrift P (normalizedWeight W r)) := by
  let a : ℂ := (-1:ℂ)^r / ((2*π:ℝ):ℂ)
  have hv := hw.vacancy
  rw [forwards_sub,forwards_smul] at hv
  rw [normalizedWeight,mul_smul_comm,forwards_smul]
  refine ⟨(of_axis hw.asymptotic.1 (green_estimate d r).1).smul a,
    (of_axis hv.1 (green_estimate d r).1).smul a,
    (of_axis hv.2 (green_estimate d r).2).smul a,?_⟩
  have he : greenDrift P (a • species W r) = a • greenDrift P (species W r) := by
    funext i x
    simp only [greenDrift,mul_smul_comm,hor,ver,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_add,mul_sub]
    ring
  rw [he]
  exact (two_drift hw).smul _

theorem shape (hw : WeightLaw P W r J) : ∃ A : ℝ, Shape P W r J A := by
  obtain ⟨ha,hb,hc,hd⟩ := weight_estimates hw
  obtain ⟨A,hA,ha⟩ := ha.exists_le
  obtain ⟨B,hB,hb⟩ := hb.exists_le
  obtain ⟨C,hC,hc⟩ := hc.exists_le
  obtain ⟨D,hD,hd⟩ := hd.exists_le
  obtain ⟨E,hE,he⟩ := hw.probability
  let U := A+B+C+D+E*A
  have he' : 0 ≤ E*A := by positivity
  obtain ⟨hu,hua,hub,huc,hud,hue⟩ :
      0 ≤ U ∧ A ≤ U ∧ B ≤ U ∧ C ≤ U ∧ D ≤ U ∧ E*A ≤ U := by
    unfold U
    exact ⟨by positivity,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨U,hu,fun i x => ?_,fun i x => ?_,fun i x => ?_,fun i x => ?_,fun i x => ?_⟩
  · exact (Complex.abs_re_le_norm _).trans (by simpa only [pow_one] using ha U hua i x)
  · exact (Complex.abs_re_le_norm _).trans (by simpa only [pow_one] using hb U hub i x)
  · have hi := width_pos i
    have hj := price_nonneg hA J i
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Pi.mul_apply,Pi.mul_apply,norm_mul]
    refine (mul_le_mul (he i x) (ha A le_rfl i x) (norm_nonneg _) (by positivity)).trans ?_
    rw [pow_one,show E / width i ^ 2 * (price A J i * width i / (width i+|x|)^(4+r)) =
      price (E*A) J i / (width i * (width i+|x|)^(4+r)) by unfold price; field_simp]
    exact div_le_div_of_nonneg_right (price_mono hue J i) (by positivity)
  · unfold h ThermalState.Fusion.realPart
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa only [pow_zero,mul_one,forward,nextRow] using hc U huc i x
  exact (Complex.abs_re_le_norm _).trans (by simpa only [pow_one] using hd U hud i x)

end RowSum

end Kpz.ThermalPressure
