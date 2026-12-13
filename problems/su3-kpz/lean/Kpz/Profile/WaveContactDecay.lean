import Kpz.Profile.WaveContactPairLag
import Kpz.Profile.WaveContactInput
import Kpz.Profile.WaveContactTail

/-!
# Exponential lag bound for a local shift

The two estimates for a difference of cuts have the same dependence
on the shift increment. Taking their minimum therefore costs just
one width logarithm in the correlation length, uniformly up to
the edge of the strip.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace Angle

def contactRate (s u : ℝ) := 1/(20096*(1+55*Real.log (2*s))*(s+|u|)^2)

def contactFactor (d s u D : ℝ) := d*Real.log (2*d)*D^2*(s+|u|)^2*Real.log (2*s)

lemma contact_log {s : ℝ} (hs : 2 ≤ s) : 1 ≤ log (2*s) :=
  (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])

lemma contactRate_mem {s : ℝ} (hs : 2 ≤ s) (u : ℝ) :
    contactRate s u ∈ Ioc (0:ℝ) 1 := by
  have hL := contact_log hs
  have hp : 0 < log (2*s) := by linarith
  have hU : 1 ≤ (s+|u|)^2 := one_le_pow₀ (by linarith [abs_nonneg u])
  have hv : 0 < (s+|u|)^2 := by linarith
  unfold contactRate
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact one_le_mul_of_one_le_of_one_le (by linarith) hU

lemma contactFactor_nonneg {d s : ℝ} (hd : 2 ≤ d) (hs : 2 ≤ s) (u D : ℝ) :
    0 ≤ contactFactor d s u D := by
  unfold contactFactor
  have h := zero_lt_one.trans_le (contact_log hd)
  have h' := zero_lt_one.trans_le (contact_log hs)
  positivity

lemma contact_price {d s : ℝ} (hd : 2 ≤ d) (hs : 2 ≤ s) (u D : ℝ) :
    D^2 * (16*π*(4*10^6*d*log (2*d)*exp 1)/contactRate s u) ≤
      7*10^14 * contactFactor d s u D := by
  have hLd : 0 < log (2*d) := zero_lt_one.trans_le (contact_log hd)
  have hLs : 0 < log (2*s) := zero_lt_one.trans_le (contact_log hs)
  have hp : 1+55*log (2*s) ≤ 56*log (2*s) := by linarith [contact_log hs]
  have hh : 16 * π * (4*10^6) * exp 1 * 20096 * 56 ≤ 7*10^14 := by
    calc
      _ ≤ 16 * (3.15:ℝ) * (4*10^6) * 2.72 * 20096 * 56 := by
        have hx : exp 1 ≤ 2.72 := by linarith [exp_one_lt_d9]
        have hy := pi_lt_d2.le
        gcongr
      _ ≤ _ := by norm_num
  rw [contactRate,one_div,div_inv_eq_mul]
  calc
    _ ≤ D^2 * (16*π*(4*10^6*d*log (2*d)*exp 1)*(20096*(56*log (2*s))*(s+|u|)^2)) := by
      gcongr
    _ = (16 * π * (4*10^6) * exp 1 * 20096 * 56) * contactFactor d s u D := by
      unfold contactFactor
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (contactFactor_nonneg hd hs u D)

end Angle

namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ]

open Angle

include A in
theorem contact_decay (hJ : J.Physical) (hq : trace q = 0)
    {i : RowIndex d} (hs : d ≤ i.2+1) {δ : ℝ} (hD : LocalDifference Q i δ)
    (u x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) (hδ : y-x ≤ δ) (l : ℕ) :
    let s := (i.2:ℝ)+1
    let z := cutDifference Q i u x y (by rw [abs_of_nonneg hx]; exact (hxy.trans hy).le)
      (by rw [abs_of_nonneg (hx.trans hxy.le)]; exact hy.le)
    ‖⟪z,averaged z l⟫_ℂ‖ ≤
      4*10^6*d*log (2*d)*exp 1*(log (2*s)*(y-x)^2 + Angle.ratio x y^2) /
        (1+contactRate s u)^l := by
  intro s z
  let B := 4*10^6*(d:ℝ)*log (2*d)*(log (2*s)*(y-x)^2 + Angle.ratio x y^2)
  have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
  have hs' : 2 ≤ s := by unfold s; exact_mod_cast S.two_le.trans hs
  have hL := contact_log hs'
  have hc : 1 ≤ 4*10^6*(d:ℝ)*log (2*d) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (contact_log hd)
  have hz : ‖z‖^2 ≤ B := hD u x y hx hxy hy hδ
  have hB := (sq_nonneg _).trans hz
  have ha : Angle.ratio x y^2 ≤ B := by
    have hm : 0 ≤ log (2*s)*(y-x)^2 := mul_nonneg (by linarith) (sq_nonneg _)
    exact (le_add_of_nonneg_left hm).trans (le_mul_of_one_le_left (add_nonneg hm (sq_nonneg _)) hc)
  have h₁ : ‖z‖*Angle.ratio x y ≤ B := by nlinarith [sq_nonneg (‖z‖-Angle.ratio x y)]
  have he := A.lag_late hJ hq i hs u x y hx hxy hy l
  have h₂ : 1 ≤ (2*s)^55 := one_le_pow₀ (by linarith)
  have hh := Abel.geometric_of_two_bounds (m := 1) (l := l)
    (by norm_num : (0:ℝ)<1/20096) h₂ (by linarith [abs_nonneg u] : 0 < s+|u|) hB
    ((norm_moment_uniform z l).trans hz) (he.trans (by rw [pow_one]; gcongr))
  rw [log_pow,Nat.cast_one,show (↑(55:ℕ):ℝ) = 55 by norm_num] at hh
  refine hh.trans_eq ?_
  have hr : (1:ℝ)/20096/((s+|u|)^2*(1+55*log (2*s))) = contactRate s u := by
    rw [div_div,contactRate]
    congr 1
    ring
  rw [hr]
  unfold B
  ring

end Continuation
end JointRows
end Kpz.Profile.Cut
