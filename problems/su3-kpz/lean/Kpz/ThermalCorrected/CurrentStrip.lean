import Kpz.ThermalCorrected.ImaginaryRatio
import Kpz.ThermalCorrected.ChargeLeg
import Kpz.ThermalRegister.CutBall

/-!
# Imaginary-time bounds for translated currents and end interactions

A pair of end interactions may use the same registers, even when
their physical supports are far apart. Bounding each term before the
change of Gibbs state keeps the estimate independent of the distance
between them.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

def stripCost (η : Bond d) (θ : ℝ) (r : ℕ) :=
  2 * (Real.exp (4*θ*‖η.h‖)^r * localityFactor η θ)

lemma stripCost_pos (η : Bond d) (θ : ℝ) (r : ℕ) : 0 < stripCost η θ r := by
  have := localityFactor_pos η θ
  unfold stripCost
  positivity

variable {θ : ℝ}

lemma strip_bound {X : Joint α d (n+1)} {x : Fin (n+1)}
    (hx : InBall x r X) (hr : r ≤ n) (ht : |t| ≤ θ) (η : Bond d) :
    ‖imaginary (free η α n) t X‖ ≤ stripCost η θ r * ‖X‖ := by
  rw [free,HZ_all]
  refine (hx.imaginary_norm η univ t hr).trans ?_
  unfold stripCost
  rw [mul_assoc 2 _ ‖X‖, mul_comm _ ‖X‖]
  have hθ := (abs_nonneg _).trans ht
  have hl := localityFactor_pos η t
  have hv := localityFactor_pos η θ
  unfold localityFactor at *
  rw [abs_of_nonneg hθ]
  gcongr

omit [Nonempty α] in
lemma current_support (J : Two d) (i : ℕ → Fin (edges n)) (a : ℕ) :
    InBall (i a).castSucc 1 (indexOp α J i a) := by
  intro j hj u w
  have h₀ : j ≠ (i a).castSucc := by rintro rfl; simp [offset] at hj
  have h₁ : j ≠ (i a).succ := by rintro rfl; simp [offset] at hj
  simpa only [indexOp,SU_E,siteMU_E,map_mul] using congrArg (siteHom α _)
    (place_away h₀ h₁ J u w)

lemma strip_wave (η : Bond d) (q : One d) (i : ℕ → Fin (edges n)) (N : ℕ)
    (k : ℝ) (ht : |t| ≤ θ) :
    ‖imaginary (free η α (edges n)) t (currentWave α η q i N k)‖ ≤
      (stripCost η θ 1 * ‖η.jcur2 q‖)*N := by
  simp only [currentWave,plane,imaginary,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]
  refine (norm_sum_le_of_le _ (n:=fun _ => stripCost η θ 1 * ‖η.jcur2 q‖) ?_).trans_eq
    (by simp [mul_comm])
  intro a _
  rw [norm_smul,norm_ph,one_mul]
  refine (strip_bound (α:=α) (current_support (density η q) i a)
    (by unfold edges;omega) ht η).trans ?_
  exact mul_le_mul_of_nonneg_left ((norm_siteHom _ _).trans ((norm_place ..).trans_eq
    (by rw [density_eq]))) (stripCost_pos _ _ _).le

lemma strip_ends {X Y : Joint α d (n+1)} {x y : Fin (n+1)}
    (hx : InBall x r X) (hy : InBall y r Y) (hr : r ≤ n)
    (hv : ‖X‖ + ‖Y‖ ≤ B) (ht : |t| ≤ θ) (η : Bond d) :
    ‖imaginary (free η α n) t (free η α n - (free η α n + (X+Y)))‖ ≤
      stripCost η θ r * B := by
  rw [sub_add_cancel_left, imaginary, Matrix.mul_neg, Matrix.neg_mul, norm_neg,
      Matrix.mul_add, Matrix.add_mul]
  refine (norm_add_le _ _).trans ((add_le_add (strip_bound hx hr ht η)
    (strip_bound hy hr ht η)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hv (stripCost_pos _ _ _).le

end Kpz.ThermalTransport.FiniteRow

