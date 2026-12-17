import Kpz.ModeExclusion.CumulantCost
import Kpz.ModeExclusion.PulsePlateau

/-!
# Ordered lower bound on a grid of measured cumulants

First take the spin scaling limit, then the size of the observation
window, and finally the number of time samples. Equal-time entries
are set to zero. A lower bound already holds for the microscopic
measurements, without convergence to a joint continuum field.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

variable {G : ℝ → ℝ} {N M t : ℕ}

def sampled (q : Matrix (Fin d) (Fin d) ℂ) (N t M : ℕ) :=
  if t = 0 then 0 else cumulantGrid q N t M

lemma lag_compare (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1) (t : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      6*observed q N t M ≤ sampled q N t M + lagCost q G t M + ε := by
  by_cases hz : t = 0
  · subst t
    refine .of_forall fun M => .of_forall fun N => ?_
    simp only [sampled,lagCost,ite_true,zero_add]
    linarith only [observed_zero hh ht hn N M,he]
  have ha := (correction_limit hg hd hh h0 ht hn t).eventually
    (lt_mem_nhds (show -(ε/2) < 0 by linarith))
  filter_upwards [eventually_curry_iff.mp ha,eventually_gt_atTop (0:ℕ)] with M hA hM
  have hb : Tendsto (fun N => corrGrid q N t M) atTop (𝓝 (squaredSignal G t M)) :=
    corrGrid_limit hg hd hh h0 ht hn t M
  filter_upwards [hA,hb.eventually (gt_mem_nhds (lt_add_of_pos_right _ (show 0 < ε/24 by
    positivity))),eventually_gt_atTop (0:ℕ)] with N hA hB hN
  rw [sampled,lagCost,ite_eq_right hz,ite_eq_right hz,cumulant_grid hh ht hn hN hM]
  change -(ε/2) < correction q N t M at hA
  linarith only [hA,hB]

lemma time_compare (hg : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1) {T : ℕ} (hT : 0 < T)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      6*lagAverage (observed q N) T M ≤
        lagAverage (sampled q N) T M + lagAverage (lagCost q G) T M + ε := by
  have h : ∀ᶠ p : ℕ × ℕ in spatialLimit, ∀ i ∈ range T, ∀ j ∈ range T,
      6*observed q p.2 (Nat.dist i j) p.1 ≤
        sampled q p.2 (Nat.dist i j) p.1 + lagCost q G (Nat.dist i j) p.1 + ε :=
    (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ =>
      eventually_curry_iff.mpr (lag_compare hg hd hh h0 ht hn (Nat.dist i j) he)
  filter_upwards [eventually_curry_iff.mp h] with M hM
  filter_upwards [hM] with N hN
  have ha := sum_le_sum fun i hi => sum_le_sum fun j hj => hN i hi j hj
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul] at ha
  have ht' := Nat.cast_pos (α:=ℝ) |>.mpr hT
  unfold lagAverage
  field_simp
  linarith only [ha]

theorem ordered_cumulant {a : ℕ} (ha₁ : 1 ≤ a) (ha : a < d)
    (hg : StrongLimit q G) (hh : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1)
    (hdec : Tendsto (response G) atTop (𝓝 0))
    {b : ℝ} (hb : b < exchangeFloor d a) :
    ∀ᶠ T in atTop, ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      b ≤ lagAverage (sampled q N) T M := by
  have hd : 2 ≤ d := by omega
  let ε := (exchangeFloor d a - b)/4
  have he : 0 < ε := by unfold ε; linarith
  have hε : (b+2*ε)/6 < exchangeFloor d a / 6 := by unfold ε; linarith
  filter_upwards [cost_small hg hd hh h0 ht hdec ε he,eventually_gt_atTop (0:ℕ)] with T hT hT'
  filter_upwards [exchange_plateau ha₁ ha hh ht hn hT' hε,
    time_compare hg hd hh h0 ht hn hT' he,hT] with M hM hM' hc
  filter_upwards [hM,hM'] with N hN hN'
  linarith only [hN,hN',hc]

end Kpz.ModeExclusion.Microscopic
