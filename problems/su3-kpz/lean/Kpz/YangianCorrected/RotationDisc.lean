import Kpz.YangianCorrected.RotationScale
import Kpz.YangianCorrected.PreservedSpin
import Kpz.YangianCorrected.CutRatio

/-!
# A common analytic disc for short rotations

On the complex disc each normalized interval and its inverse have
norm at most an exponential in the modulus of the parameter, with
the same constant for every register size and truncation.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Rotation

open Fundamental Fundamental.Braid PowerSeries Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {s p : ℕ} {z : ℂ} {K D b : ℝ}
open Metric

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M : ℕ → Block (Mat α)} {Q Z : Cartesian (Mat α)} {U : ℂ → PairM (SymIdx 2 s) α}


def growthRate (D : ℝ) := 2 * (Symmetric.error 0 1 D + Real.exp (4*D))

lemma growthRate_pos (D : ℝ) : 0 < growthRate D := by
  unfold growthRate Symmetric.error
  positivity

structure Disc (D b : ℝ) : Prop where
  positive : 0 < b
  small : b ≤ 1/2
  tight : growthRate D * b ≤ 1/2

theorem disc_exists (D : ℝ) : ∃ b, Disc D b := by
  have h := growthRate_pos D
  refine ⟨min (1/2) ((1/2)/growthRate D),?_,?_,?_⟩
  · positivity
  · exact min_le_left ..
  · rw [mul_comm]
    exact (le_div_iff₀ h).mp (min_le_right ..)

namespace Disc

lemma linear (hb : Disc D b) (h : Approximation M p s D U)
    (hz : ‖z‖ < b) : ‖U z - 1‖ ≤ growthRate D * ‖z‖ := by
  refine (h.linear_growth (hz.trans_le hb.small)).trans ?_
  have hs : (1:ℝ) ≤ s := by exact_mod_cast h.controlled.size
  unfold growthRate Symmetric.error
  rw [Nat.cast_one,one_pow,div_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_self (by positivity) (one_le_pow₀ hs)) le_rfl)
    (by norm_num)) (norm_nonneg _)

lemma near (hb : Disc D b) (h : Approximation M p s D U)
    (hz : ‖z‖ < b) : ‖U z - 1‖ ≤ 1/2 :=
  (hb.linear h hz).trans ((mul_le_mul_of_nonneg_left hz.le (growthRate_pos _).le).trans hb.tight)

lemma bound (hb : Disc D b) (h : Approximation M p s D U)
    (hz : ‖z‖ < b) : ‖U z‖ ≤ 2 := by
  have hi := norm_le_norm_sub_add (U z) 1
  rw [norm_one] at hi
  linarith only [hi,hb.near h hz]

def operator (hb : Disc D b) (h : Approximation M p s D U)
    (hz : ‖z‖ < b) : (PairM (SymIdx 2 s) α)ˣ := (near_inverse (hb.near h hz)).1.unit

lemma operator_value (hb : Disc D b) (h : Approximation M p s D U)
    (hz : ‖z‖ < b) : ↑(hb.operator h hz) = U z := rfl

lemma bounded (hb : Disc D b) (h : Approximation M p s D U)
    (hz : ‖z‖ < b) : Bounded (hb.operator h hz) 2 := by
  refine ⟨hb.bound h hz,?_⟩
  rw [← Ring.inverse_unit,operator_value]
  exact (near_inverse (hb.near h hz)).2

lemma exponential (hb : Disc D b) (h : Approximation M p s D U)
    (hz : ‖z‖ < b) :
    Bounded (hb.operator h hz) (Real.exp (2*growthRate D * ‖z‖)) := by
  let V := hb.operator h hz
  have hg := growthRate_pos D
  have hp : 0 ≤ growthRate D * ‖z‖ := by positivity
  have he := Real.add_one_le_exp (2*growthRate D * ‖z‖)
  have hx : ‖(V:PairM (SymIdx 2 s) α) - 1‖ ≤ growthRate D * ‖z‖ := hb.linear h hz
  have hi : ‖(↑V⁻¹:PairM (SymIdx 2 s) α) - 1‖ ≤ 2 * (growthRate D * ‖z‖) := by
    rw [norm_sub_rev,show (1 : PairM (SymIdx 2 s) α) - ↑V⁻¹ = ↑V⁻¹ * ((V:PairM (SymIdx 2 s) α)-1) by rw [mul_sub,Units.inv_mul,mul_one]]
    exact (norm_mul_le ..).trans (mul_le_mul (hb.bounded h hz).2 hx (norm_nonneg _) (by norm_num))
  constructor
  · refine (norm_le_norm_sub_add _ 1).trans ?_
    rw [norm_one]
    linarith only [hx,he,hp]
  · refine (norm_le_norm_sub_add _ 1).trans ?_
    rw [norm_one]
    linarith only [hi,he]

end Disc

lemma Disc.smaller (hb : Disc D b) (hz : ‖z‖ ≤ b/2) : ‖z‖ < b :=
  by linarith [hb.positive]

theorem Disc.discrepancy_le (hb : Disc D b) (hu : Approximation M p s D U)
    (hm : Solution (basis Q) (-double Z) M) (hQ : ∀ i, (Q i)ᴴ = Q i)
    (hK : 1 ≤ K) (hq : ‖Q‖ ≤ K) (ht : ‖Z‖ ≤ K)
    (hp : 0 < p) (hz : ‖z‖ ≤ b/2) :
    ‖discrepancy s (jointAux α s) (jointQ s Q) (hb.operator hu (hb.smaller hz)) z‖ ≤
      800*K^2/s := by
  have hs := hu.controlled.size
  have hh := hb.smaller hz
  have hk := zero_le_one.trans hK
  have he := hh.le.trans hb.small
  refine discrepancy_bound hs (hb.bounded hu hh)
    (act_fixed (hu.rotates hm hQ he)) hK ((jointQ_norm ..).trans hq)
    ((jointQ_norm ..).trans ht) (by linarith) ?_
  intro i
  refine (small_equation hm hq ht hu hb.positive hb.small (by norm_num : (0:ℝ) ≤ 2)
    (fun _ h => hb.bound hu h) hz i).trans ?_
  rw [show 4 * 2 * (3*K) = 24*K by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_self_pow₀ (by exact_mod_cast hs) hp.ne')

end Kpz.Yangian.Corrected.Symmetric.Rotation

