import Kpz.ThermalCorrected.DriveValue

/-!
# The sum of the sources of the response

The source of the response decays with the distance to the measured cut.
Its sum over all distances is close to the mean number of sites per cut
that begins a cell, and the error is inversely proportional to the spin
of the register.
-/

noncomputable section

open Finset

namespace Kpz.ThermalTransport.FiniteRow

open Renewal

section Constants
open Kpz.ThermalState.Block
variable {m : ℕ} {L : Law} (R : Cluster.Rates L m)

/-- Second moment of the exponential decay of the source. -/
def Renewal.Cluster.Rates.driveMoment (e : ℕ) : ℝ :=
  ∑' k : ℕ, (1+(e:ℝ)+k)^2*(R.cutRate^2)^k

/-- Pointwise constant for the source. -/
def Renewal.Cluster.Rates.drivePrice (f σ : ℝ) : ℝ :=
  L.c*R.cellMass + L.K*(1+R.cellMass) + R.driveCost f σ

/-- Constant for the sum of the source with one power of the distance. -/
def Renewal.Cluster.Rates.driveMass (e : ℕ) (f σ : ℝ) : ℝ :=
  R.drivePrice f σ*R.driveMoment e

lemma decay_pos : 0 < R.cutRate^2 := pow_pos (cutRate_pos R) 2

lemma decay_lt : R.cutRate^2 < 1 :=
  pow_lt_one₀ (cutRate_pos R).le (cutRate_lt R) two_ne_zero

lemma drive_summable (e : ℕ) : Summable fun k : ℕ => (1+(e:ℝ)+k)^2*(R.cutRate^2)^k := by
  have hr : ‖R.cutRate^2‖ < 1 := by
    rw [Real.norm_of_nonneg (decay_pos R).le]
    exact decay_lt R
  have h₀ := (summable_pow_mul_geometric_of_norm_lt_one 0 hr).mul_left ((1+(e:ℝ))^2)
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (2*(1+(e:ℝ)))
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  refine ((h₀.add h₁).add h₂).congr fun k => ?_
  ring

lemma driveMoment_nonneg (e : ℕ) : 0 ≤ R.driveMoment e :=
  tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (pow_nonneg (decay_pos R).le _)

lemma drivePrice_nonneg {f σ : ℝ} (hf : 0 ≤ f) (hσ : 0 ≤ σ) : 0 ≤ R.drivePrice f σ := by
  have h₁ := R.driveCost_nonneg hf hσ
  have h₂ := R.cellMass_nonneg
  have h₃ := L.cpos
  have h₄ := L.bound
  unfold Renewal.Cluster.Rates.drivePrice
  positivity

lemma driveMass_nonneg (e : ℕ) {f σ : ℝ} (hf : 0 ≤ f) (hσ : 0 ≤ σ) : 0 ≤ R.driveMass e f σ :=
  mul_nonneg (drivePrice_nonneg R hf hσ) (driveMoment_nonneg R e)

end Constants

namespace SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d e s m δ k : ℕ} [NeZero d] {ε f : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}

namespace Sweeps
variable (H : Sweeps W S e ε) (hs : 0 < s) (R : Cluster.Rates (law η β Θ) m)
  (hq : 2*ε ≤ R.q) (hm : e ≤ m+1) (he : e ≤ δ)
  (hf : ∀ D, e ≤ D → 2*ε*‖measuredAt (W (D+δ)) S D e 2‖ ≤ f)
  (hFT : ∀ D, e ≤ D → ‖measuredAt (W (D+δ)) S D e 2 - axis (Symmetric.spin s) _‖ ≤ f)
include H hs hq hm he hf hFT

lemma drive_close (k : ℕ) :
    ‖drive Θ W S e m δ (e+k) - (((law η β Θ).c*Cell.after (law η β Θ) m k : ℝ) : ℂ)‖ ≤
      ((law η β Θ).K*(1+R.cellMass)*(R.cutRate^2)^δ + R.driveCost f ‖S 2‖/s) *
        ((1+(e:ℝ)+k)*(R.cutRate^2)^k) := by
  have h₀ : 0 ≤ f := (norm_nonneg _).trans (hFT e le_rfl)
  have hd := R.driveCost_nonneg h₀ (norm_nonneg (S 2))
  have hC := R.cellMass_nonneg
  have hK := (law η β Θ).bound
  have hx := (decay_pos R).le
  have h₁ := H.drive_mass (Θ:=Θ) hs R hq hm he (Nat.le_add_right e k) (hf _ (Nat.le_add_right e k))
    (hFT _ (Nat.le_add_right e k))
  have h₂ := beyondMass_limit (n:=e+k+δ) (E:=k) (δ:=e+δ) R (by omega)
  rw [Nat.add_sub_cancel_left] at h₁
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub] at h₂
  have h₃ : (R.cutRate^2)^(e+δ) ≤ (R.cutRate^2)^δ :=
    pow_le_pow_of_le_one hx (decay_lt R).le (Nat.le_add_left δ e)
  have hy : 0 ≤ (R.cutRate^2)^k := pow_nonneg hx _
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₄ : (law η β Θ).K*(1+R.cellMass)*(R.cutRate^2)^(e+δ)*(R.cutRate^2)^k ≤
      (law η β Θ).K*(1+R.cellMass)*(R.cutRate^2)^δ*((1+(e:ℝ)+k)*(R.cutRate^2)^k) := by
    have h₅ : (R.cutRate^2)^k ≤ (1+(e:ℝ)+k)*(R.cutRate^2)^k :=
      le_mul_of_one_le_left hy (by have : (0:ℝ) ≤ (e:ℝ)+k := by positivity
                                   linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by positivity)) h₅ hy (by positivity)
  push_cast
  rw [add_comm,← add_assoc 1 (e:ℝ) (k:ℝ)]
  exact (add_le_add h₄ le_rfl).trans_eq (add_mul _ _ _).symm

lemma drive_bound (k : ℕ) :
    ‖drive Θ W S e m δ (e+k)‖ ≤ R.drivePrice f ‖S 2‖ * ((1+(e:ℝ)+k)*(R.cutRate^2)^k) := by
  have h₀ : 0 ≤ f := (norm_nonneg _).trans (hFT e le_rfl)
  have hd := R.driveCost_nonneg h₀ (norm_nonneg (S 2))
  have hC := R.cellMass_nonneg
  have hK := (law η β Θ).bound
  have hc := (law η β Θ).cpos
  have hx := (decay_pos R).le
  have hy : 0 ≤ (R.cutRate^2)^k := pow_nonneg hx _
  have h₁ := H.drive_close hs R hq hm he hf hFT k
  have h₂ : (law η β Θ).c*Cell.after (law η β Θ) m k ≤
      (law η β Θ).c*R.cellMass*((1+(e:ℝ)+k)*(R.cutRate^2)^k) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((after_decay R k).trans
      (mul_le_mul_of_nonneg_left ?_ hC)) hc.le
    exact le_mul_of_one_le_left hy (by have : (0:ℝ) ≤ (e:ℝ)+k := by positivity
                                       linarith)
  have h₃ : 0 ≤ (law η β Θ).c*Cell.after (law η β Θ) m k := mul_nonneg hc.le (Cell.after_nonneg ..)
  have h₄ : (R.cutRate^2)^δ ≤ 1 := pow_le_one₀ hx (decay_lt R).le
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₅ : R.driveCost f ‖S 2‖/s ≤ R.driveCost f ‖S 2‖ := div_le_self hd hs₁
  have h := norm_le_norm_sub_add (drive Θ W S e m δ (e+k))
    (((law η β Θ).c*Cell.after (law η β Θ) m k : ℝ) : ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg h₃] at h
  refine h.trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold Cluster.Rates.drivePrice
  have h₆ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (law η β Θ).K*(1+R.cellMass) by positivity)
  linarith

/-- The source has a finite first moment. -/
theorem drive_moment :
    Summable (fun k => ‖drive Θ W S e m δ (e+k)‖*(1+(e:ℝ)+k)) ∧
      ∑' k, ‖drive Θ W S e m δ (e+k)‖*(1+(e:ℝ)+k) ≤ R.driveMass e f ‖S 2‖ := by
  have ht (k : ℕ) : ‖drive Θ W S e m δ (e+k)‖*(1+(e:ℝ)+k) ≤
      R.drivePrice f ‖S 2‖ * ((1+(e:ℝ)+k)^2*(R.cutRate^2)^k) :=
    (mul_le_mul_of_nonneg_right (H.drive_bound hs R hq hm he hf hFT k) (by positivity)).trans_eq
      (by ring)
  have hs' := (drive_summable R e).mul_left (R.drivePrice f ‖S 2‖)
  have h := hs'.of_nonneg_of_le (fun k => by positivity) ht
  exact ⟨h,(h.tsum_le_tsum ht hs').trans_eq tsum_mul_left⟩

/-- The sum of the source is the mean spacing of the selected cuts. -/
theorem drive_total (hδ : (R.cutRate^2)^δ ≤ 1/s) :
    Summable (fun k => drive Θ W S e m δ (e+k)) ∧
      ‖∑' k, drive Θ W S e m δ (e+k) - (((law η β Θ).survival m)⁻¹ : ℝ)‖ ≤
        R.driveMass e f ‖S 2‖/s := by
  have h₀ : 0 ≤ f := (norm_nonneg _).trans (hFT e le_rfl)
  have hd := R.driveCost_nonneg h₀ (norm_nonneg (S 2))
  have hC := R.cellMass_nonneg
  have hK := (law η β Θ).bound
  have hc := (law η β Θ).cpos
  have hs₀ : (0:ℝ) < s := by exact_mod_cast hs
  have hx := (decay_pos R).le
  have ht (k : ℕ) : ‖drive Θ W S e m δ (e+k) -
      (((law η β Θ).c*Cell.after (law η β Θ) m k : ℝ) : ℂ)‖ ≤
      R.drivePrice f ‖S 2‖/s * ((1+(e:ℝ)+k)^2*(R.cutRate^2)^k) := by
    refine (H.drive_close hs R hq hm he hf hFT k).trans ?_
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx _)) (by positivity)
      (div_nonneg (drivePrice_nonneg R h₀ (norm_nonneg _)) hs₀.le)
    · have h := mul_le_mul_of_nonneg_left hδ (show 0 ≤ (law η β Θ).K*(1+R.cellMass) by positivity)
      have h' : 0 ≤ (law η β Θ).c*R.cellMass/s := by positivity
      unfold Cluster.Rates.drivePrice
      rw [add_div,add_div]
      rw [mul_one_div] at h
      linarith
    · have : (0:ℝ) ≤ (e:ℝ)+k := by positivity
      nlinarith
  have hs' := (drive_summable R e).mul_left (R.drivePrice f ‖S 2‖/s)
  have h₁ : Summable fun k => ‖drive Θ W S e m δ (e+k) -
      (((law η β Θ).c*Cell.after (law η β Θ) m k : ℝ) : ℂ)‖ :=
    hs'.of_nonneg_of_le (fun k => norm_nonneg _) ht
  have ha := (Cell.after_total (law η β Θ) m).mul_left (law η β Θ).c
  have he' : (law η β Θ).c*(Cell.intensity (law η β Θ) m)⁻¹ = ((law η β Θ).survival m)⁻¹ := by
    rw [Cell.intensity,mul_inv,mul_inv_cancel_left₀ hc.ne']
  rw [he'] at ha
  have ha' := Complex.hasSum_ofReal.mpr ha
  have h₂ : Summable fun k => drive Θ W S e m δ (e+k) :=
    (h₁.of_norm.add ha'.summable).congr fun k => sub_add_cancel _ _
  refine ⟨h₂,?_⟩
  rw [← ha'.tsum_eq,← h₂.tsum_sub ha'.summable]
  refine (norm_tsum_le_tsum_norm h₁).trans ((h₁.tsum_le_tsum ht hs').trans_eq ?_)
  rw [tsum_mul_left,Cluster.Rates.driveMass,Cluster.Rates.driveMoment]
  ring

end Sweeps
end SpinMoment
end Kpz.ThermalTransport.FiniteRow
