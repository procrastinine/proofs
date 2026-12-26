import Kpz.ThermalCorrected.DriveSum
import Kpz.ThermalCorrected.PairAfter
import Kpz.ThermalCorrected.CutLimit
import Kpz.ThermalCorrected.MarginExpansion

/-!
# The response far from the right end

The response depends on the length of the chain behind the measured cut
only through an exponentially small term. One fixed length can therefore
be used for all measured cuts that are far from the right end.
-/

noncomputable section

open Finset

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n j e s m δ δ' D o k : ℕ} [NeZero d] {ε J : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}

lemma axis_norm (hs : 0 < s) : ‖axis (Symmetric.spin s) (Cfg d n)‖ ≤ s := by
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  rw [axis_eq]
  refine (Pair.norm_aux _).trans ((Pair.norm_spin s 2).trans ?_)
  linarith

/-- A constant for the measured operator that does not depend on the spin. -/
def probeCost (J σ : ℝ) (e : ℕ) : ℝ := 2*J*(1+2*J*(e*σ)) + 2*J*(e*σ)

lemma probeCost_nonneg {σ : ℝ} (hJ : 0 ≤ J) (hσ : 0 ≤ σ) : 0 ≤ probeCost J σ e := by
  unfold probeCost
  positivity

section Probe
variable {V : Steps (Joint (SymIdx 2 s) d n)} (H : Strip V S e (J/s)) (hs : 0 < s) (hJ : 0 ≤ J)
  (he : e ≤ j) (hj : j+e ≤ n)
include H hs hJ he hj

lemma measured_axis :
    ‖measuredAt V S j e 2 - axis (Symmetric.spin s) _‖ ≤ probeCost J ‖S 2‖ e/s := by
  have hs₀ : (0:ℝ) < s := by exact_mod_cast hs
  have h := H.measured_close (div_nonneg hJ hs₀.le) he hj 2
  rw [← axis_eq] at h
  refine h.trans ?_
  have h₁ : 0 ≤ 2*J*(1+2*J*(e*‖S 2‖)) := by positivity
  rw [probeCost,add_div]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (div_nonneg h₁ hs₀.le))
  ring

lemma measured_axis' :
    ‖measuredAt V S j e 2 - axis (Symmetric.spin s) _‖ ≤ probeCost J ‖S 2‖ e :=
  (measured_axis H hs hJ he hj).trans
    (div_le_self (probeCost_nonneg hJ (norm_nonneg _)) (by exact_mod_cast hs))

lemma measured_small : 2*(J/s)*‖measuredAt V S j e 2‖ ≤ probeCost J ‖S 2‖ e := by
  have hs₀ : (0:ℝ) < s := by exact_mod_cast hs
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h := H.measured_close (div_nonneg hJ hs₀.le) he hj 2
  rw [← axis_eq] at h
  have h₁ := norm_le_norm_sub_add (measuredAt V S j e 2) (axis (Symmetric.spin s) (Cfg d n))
  have h₂ := axis_norm (d:=d) (n:=n) hs
  have h₃ : 2*(J/s)*(e*‖S 2‖) ≤ 2*J*(e*‖S 2‖) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_self hJ hs₁) (by norm_num))
      (by positivity)
  have h₄ : ‖measuredAt V S j e 2‖ ≤ s*(1+2*J*(e*‖S 2‖)) := by
    have : 2*J*(e*‖S 2‖) ≤ s*(2*J*(e*‖S 2‖)) := le_mul_of_one_le_left (by positivity) hs₁
    linarith
  have h₅ : 0 ≤ 2*J*(e*‖S 2‖) := by positivity
  calc
    _ ≤ 2*(J/s)*(s*(1+2*J*(e*‖S 2‖))) := by gcongr
    _ = 2*J*(1+2*J*(e*‖S 2‖)) := by field_simp
    _ ≤ _ := le_add_of_nonneg_right h₅

lemma measured_norm : ‖measuredAt V S j e 2‖ ≤ (1+probeCost J ‖S 2‖ e)*s := by
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₁ := norm_le_norm_sub_add (measuredAt V S j e 2) (axis (Symmetric.spin s) (Cfg d n))
  have h₂ := axis_norm (d:=d) (n:=n) hs
  have h₃ := measured_axis' H hs hJ he hj
  have h₄ := probeCost_nonneg (e:=e) hJ (norm_nonneg (S 2))
  nlinarith

lemma reading_seen :
    ‖auxHom (SymIdx 2 s) (Cfg d n) (reading s) * seen V j (measuredAt V S j e) 0 2‖ ≤
      6*(1+probeCost J ‖S 2‖ e) := by
  have hs₀ : (0:ℝ) < s := by exact_mod_cast hs
  refine (norm_mul_le _ _).trans ?_
  rw [Strip.seen_norm]
  refine (mul_le_mul ((Pair.norm_aux _).trans (reading_norm hs)) (measured_norm H hs hJ he hj)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

end Probe

/-- The shorter chain sees the same operator. -/
lemma Sweeps.reply_weight (H : Sweeps W S e ε) (hD : e ≤ D) (he : e ≤ δ') (hd : δ' ≤ δ) :
    reply Θ W S e δ' D = endWeight η β Θ (n:=D+δ)
      (auxHom (SymIdx 2 s) (Cfg d (D+δ)) (reading s) *
        seen (W (D+δ)) D (measuredAt (W (D+δ)) S D e) 0 2) (D+δ') := by
  have h : 0+(D+δ') ≤ D+δ := by omega
  have h₁ := H.seen_shift (S:=S) (a:=0) (j:=D) (e:=e) h (Nat.zero_le _) hD (by omega) 2
  have h₂ := free_shift (η:=η) (β:=β) (Θ:=Θ) (a:=0) (l:=D+δ') h (by omega)
  simp only [Nat.zero_add] at h₁ h₂
  have h₃ : auxHom (SymIdx 2 s) (Cfg d (D+δ)) (reading s) =
      pad (D+δ) 0 (auxHom (SymIdx 2 s) (Cfg d (D+δ')) (reading s)) := (pad_aux _).symm
  rw [reply,answer,scalar_reading,endWeight,h₁,← h₂,← pad_site,h₃,
    ← pad_mul _ _ h,← pad_mul _ _ h,ntr_shift h,Nat.sub_zero]

/-- The response is almost independent of the length behind the cut. -/
theorem Sweeps.reply_change (H : Sweeps W S e (J/s)) (hs : 0 < s) (hJ : 0 ≤ J)
    (R : Cluster.Rates (law η β Θ) m) (hD : e ≤ D) (he : e ≤ δ') (hd : δ' ≤ δ) :
    ‖reply Θ W S e δ D - reply Θ W S e δ' D‖ ≤
      2*(R.cutCost*(6*(1+probeCost J ‖S 2‖ e)))*R.cutRate^(δ'-e) := by
  let G := auxHom (SymIdx 2 s) (Cfg d (D+δ)) (reading s) *
    seen (W (D+δ)) D (measuredAt (W (D+δ)) S D e) 0 2
  have hG : Past (D+e) G := (Misses.aux _).mul ((H.strip (D+δ)).seen_past
    ((H.strip (D+δ)).measured_misses hD (fun _ h => .inr h) 2))
  have hn := reading_seen (H.strip (D+δ)) hs hJ hD (by omega)
  obtain ⟨Φ,hΦ⟩ := endWeight_limit R hG (by omega)
  have h₁ := hΦ (δ-e) (by omega)
  have h₂ := hΦ (δ'-e) (by omega)
  rw [show D+e+(δ-e) = D+δ by omega,← H.reply_weight hD (by omega) le_rfl] at h₁
  rw [show D+e+(δ'-e) = D+δ' by omega,← H.reply_weight hD he hd] at h₂
  have hr := cutRate_pos R
  have hC : 0 ≤ R.cutCost := (add_nonneg (law η β Θ).cpos.le (law η β Θ).bound).trans (cutCost_ge R)
  have h₃ : R.cutRate^(δ-e) ≤ R.cutRate^(δ'-e) :=
    pow_le_pow_of_le_one hr.le (cutRate_lt R).le (by omega)
  have h₄ : R.cutCost*‖G‖ ≤ R.cutCost*(6*(1+probeCost J ‖S 2‖ e)) :=
    mul_le_mul_of_nonneg_left hn hC
  have hp : 0 ≤ R.cutRate^(δ'-e) := pow_nonneg hr.le _
  have h₅ : 0 ≤ R.cutCost*‖G‖ := mul_nonneg hC (norm_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((law η β Θ).c:ℂ)*Φ) _).trans ?_
  rw [norm_sub_rev _ (reply _ _ _ _ δ' D)]
  have h₆ := mul_le_mul h₄ h₃ (pow_nonneg hr.le _) (h₅.trans h₄)
  have h₇ := mul_le_mul_of_nonneg_right h₄ hp
  linarith

/-- The response is bounded uniformly in the spin of the register. -/
lemma Sweeps.reply_bound (H : Sweeps W S e (J/s)) (hs : 0 < s) (hJ : 0 ≤ J) (hD : e ≤ D) (he : e ≤ δ) :
    ‖reply Θ W S e δ D‖ ≤
      ((law η β Θ).c+(law η β Θ).K)*(6*(1+probeCost J ‖S 2‖ e)) := by
  rw [H.reply_weight hD he le_rfl]
  exact (endWeight_bound (T:=Θ) le_rfl).trans (mul_le_mul_of_nonneg_left
    (reading_seen (H.strip (D+δ)) hs hJ hD (by omega))
    (add_nonneg (law η β Θ).cpos.le (law η β Θ).bound))

end Kpz.ThermalTransport.FiniteRow.SpinMoment
