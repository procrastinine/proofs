import Kpz.Profile.ScatterMomentScale
import Kpz.Profile.ScatterMomentOptimizer

/-!
# Optimizing three phases

For a given row and a dimensionless rapidity, two opposite rows
provide a lower bound on the first absolute frequency moment.
We choose the coefficients of the three phases to minimize the
denominator, then optimize the width explicitly.
-/

noncomputable section

open Matrix Real MeasureTheory

namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {d a : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ} {α r c L W b : ℝ}

namespace Optical

private lemma optimal_weights {M m L P : ℝ} (hP : 0 < P) (hL : 0 ≤ L) (h₂ : 2*L^2 ≤ P)
    (h : ∀ u t : ℝ, 0 ≤ u → 0 ≤ 1-2*u^2 → 0 < t → t^2 = 1-u^2 →
      (1-2*u^2)*(m / √P)+u*(m*L/P) ≤ t^3*M) :
    m / √(P-L^2) ≤ M := by
  let X := √P
  let Y := √(P-L^2)
  have hX : 0 < X := Real.sqrt_pos.mpr hP
  have hY : 0 < Y := Real.sqrt_pos.mpr (by linarith)
  have ex : X^2 = P := Real.sq_sqrt hP.le
  have ey : Y^2 = P-L^2 := Real.sq_sqrt (by linarith)
  have hp : 0 ≤ 1-2*(L/X)^2 := by
    rw [sub_nonneg,div_pow,ex,←mul_div_assoc,div_le_iff₀ hP,one_mul]
    exact h₂
  have he : (Y/X)^2 = 1-(L/X)^2 := by
    rw [div_pow,div_pow,ey,ex]
    field_simp
  have hh := h (L/X) (Y/X) (by positivity) hp (by positivity) he
  apply le_of_mul_le_mul_left _ (show 0 < (Y/X)^3 by positivity)
  refine le_trans (le_of_eq ?_) hh
  change (Y/X)^3 * (m / Y) = (1-2*(L/X)^2)*(m/X)+L/X*(m*L/P)
  rw [← ex] at ey ⊢
  field_simp
  linear_combination m*ey

lemma scaled_loss_mono {c' : ℝ} (hc : 0 < c) (hcc : c ≤ c')
    (hL : L ≤ 4*r^2/(4*r^2+c)) :
    c*L ≤ lossRatio c' r := by
  apply le_trans _ (lossRatio_mono hc hcc r)
  rw [lossRatio,mul_comm (4*r^2) c,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hL hc.le

end Optical

open Optical

theorem StrongLimit.frequency_phase_bound (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (ha₁ : 1 ≤ a) (ha : a < d) (hr : 0 ≤ r) (hα : 0 < α)
    (hc : 0 < c) (hcc : c ≤ varianceRatio d a) (hL : 0 ≤ L)
    (hcl : L ≤ 4*r^2/(4*r^2+c)) (hL2 : 2*L^2 ≤ 1+α^4*(r^2+1/4)^2) :
    let V := r^2+1/4
    let P := 1+α^4*V^2
    (2*r*α*c/V)/√(P-L^2) ≤ freqMoment μ 1 := by
  intro V P
  have hV : 0 < V := by unfold V; positivity
  have hP : 0 < P := by unfold P; positivity
  apply optimal_weights hP hL hL2
  intro u t hu hp ht₀ he
  apply le_trans _ (H.three_phase hd hq h₀ ht hμ ha₁ ha hr hα hu hp ht₀ he)
  change (1-2*u^2)*(2*r*α*c/V/√P)+u*(2*r*α*c/V*L/P) ≤
    (1-2*u^2)*(2*r*α*varianceRatio d a/(V*√P))+u*(2*r*α*lossRatio (varianceRatio d a) r/(V*P))
  rw [div_div,div_mul_eq_mul_div,div_div,mul_assoc (2*r*α) c L]
  have hl := scaled_loss_mono hc hcc hcl
  gcongr

/-- Here b is four times the squared rapidity ratio and W is the
dimensionless squared width times the shifted squared rapidity. -/
theorem StrongLimit.frequency_phase_squared (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (ha₁ : 1 ≤ a) (ha : a < d) (hc : 0 < c) (hcc : c ≤ varianceRatio d a)
    (hb : 0 < b) (hW : 0 < W) (hL : 0 ≤ L)
    (hcl : L ≤ b/(b+c)) (hL2 : 2*L^2 ≤ 1+W^2) :
    64*b*W*c^2 / ((1+b)^3*(1+W^2-L^2)) ≤ (freqMoment μ 1)^2 := by
  let r := √(b/4)
  let V := r^2+1/4
  let α := √(W/V)
  have hr : 0 < r := by unfold r; positivity
  have hV : 0 < V := by unfold V; positivity
  have hα : 0 < α := by unfold α; positivity
  have er : r^2 = b/4 := Real.sq_sqrt (by positivity)
  have eV : V = (1+b)/4 := by unfold V; rw [er]; ring
  have ea : α^2 = W/V := Real.sq_sqrt (by positivity)
  have eb : 4*r^2 = b := by rw [er];ring
  have ef : α^4*V^2 = W^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,ea]
    field_simp
  have h := H.frequency_phase_bound hd hq h₀ ht hμ ha₁ ha hr.le hα hc hcc hL
    (by rwa [eb]) (by change 2*L^2 ≤ 1+α^4*V^2; rwa [ef])
  change 2*r*α*c/V/√(1+α^4*V^2-L^2) ≤ freqMoment μ 1 at h
  rw [ef] at h
  have hP : 0 < 1+W^2-L^2 := by nlinarith
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h 2)
  rw [div_pow,Real.sq_sqrt hP.le,div_pow,mul_pow,mul_pow,mul_pow,er,ea,eV]
  field_simp
  ring

theorem StrongLimit.frequency_phase_optimal (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (ha₁ : 1 ≤ a) (ha : a < d) (hc : 0 < c) (hcc : c ≤ varianceRatio d a)
    (hb : 0 < b) (hL : 0 ≤ L)
    (hcl : L ≤ b/(b+c)) (hL2 : 3*L^2 ≤ 2) :
    (32*b*c^2)^2 / ((1+b)^6*(1-L^2)) ≤ (freqMoment μ 1)^4 := by
  let W := √(1-L^2)
  have hW : 0 < W := Real.sqrt_pos.mpr (by linarith)
  have eW : W^2 = 1-L^2 := Real.sq_sqrt (by linarith)
  have h := H.frequency_phase_squared hd hq h₀ ht hμ ha₁ ha hc hcc hb hW hL hcl (by linarith)
  rw [show 1+W^2-L^2=2*W^2 by linarith] at h
  rw [show (4:ℕ)=2*2 by decide,pow_mul]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h 2)
  rw [← eW]
  field_simp
  ring

end Kpz.Profile
