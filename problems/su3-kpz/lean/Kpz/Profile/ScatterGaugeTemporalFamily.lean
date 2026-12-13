import Kpz.Profile.ScatterGaugeTemporalMark
import Kpz.Profile.ScatterGaugeVelocity

/-!
# Separated cutoffs for the time law

The time approximants are averaged over a fixed number of geometric
scales. This number will be taken large before any scale is fixed.
The common relative position in all terms eliminates a rapidity loss
in the separation estimate.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

structure Family (e : Fin m → ℝ) (η : ℝ) : Prop where
  count : 1 ≤ m
  limit : η ≤ 1/128
  pos : ∀ i, 0 < e i
  small : ∀ i, e i ≤ η
  ratio : ∀ i k, i < k → 96*e i ≤ (1/(6*m:ℝ))*e k

namespace Family

theorem exists_family (hm : 1 ≤ m) (hη : 0 < η) (hu : η ≤ 1/128) :
    ∃ e : Fin m → ℝ, Family e η := by
  let R : ℝ := 576*m
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hR : 1 ≤ R := by unfold R;linarith
  refine ⟨fun i => η*R^i.val/R^m,hm,hu,fun i => by positivity,?_,?_⟩
  · intro i
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR i.isLt.le) hη.le
  intro i k hik
  have hr : R*R^i.val ≤ R^k.val := by
    rw [←pow_succ']
    exact pow_le_pow_right₀ hR hik
  rw [←mul_div_assoc,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    dsimp [R] at hr ⊢
    field_simp
    linarith only [hr]) (by positivity)

variable (f : Family e η)

include f

lemma count_pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from f.count)

lemma scale_large (d : ℕ) :
    ∀ᶠ N : ℝ in atTop, 0 < N ∧ ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i := by
  refine (eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr fun i => ?_)
  have ht := tendsto_id.atTop_mul_const (f.pos i)
  exact (ht.eventually_ge_atTop 8).and (ht.eventually_ge_atTop d)

lemma apart (a : Fin (d-1)) (hp : p ∈ zone) (hn : 0 < N)
    (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i)
    (i k : Fin m) (hik : i < k) : markRadius (timeMark a (N*e i) p) ≤
      1/(6*m:ℝ)*markRadius (timeMark a (N*e k) p) := by
  refine (mark_radius_range a hp (hM i).1 (hM i).2).2.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (mark_radius_range a hp (hM k).1 (hM k).2).1 (by positivity)))
  convert mul_le_mul_of_nonneg_right (f.ratio i k hik)
    (show 0 ≤ N*(1+|p.2|)/32 by positivity) using 1 <;> ring

end Family

def temporalMarks (a : Fin (d-1)) (e : Fin m → ℝ) (N : ℝ) (p : Place) :=
  fun i (_ : Unit) => timeMark a (N*e i) p

def temporalCoeffs (C : Cutoff) (a : Fin (d-1)) (e : Fin m → ℝ) (N s : ℝ) (p : Place) :=
  fun i (_ : Unit) => residual C d (e i) s p * (1+|p.2|)^2 *
    markVariance (timeMark a (N*e i) p) / (m*e i^2)

def timeScale (a : Fin (d-1)) := 1152/varianceRatio d (height a)

def timeMass (a : Fin (d-1)) (B : ℝ) := 20*varianceRatio d (height a)*B

lemma height_pos (a : Fin (d-1)) : 0 < varianceRatio d (height a) := by
  have := a.isLt
  exact varianceRatio_pos (by omega) (by unfold height;omega) (by unfold height;omega)

lemma scale_pos (a : Fin (d-1)) : 0 < timeScale a := div_pos (by norm_num) (height_pos a)

lemma mass_pos (a : Fin (d-1)) (hB : 1 ≤ B) : 0 < timeMass a B :=
  mul_pos (mul_pos (by norm_num) (height_pos a)) (by linarith)

theorem temporal_denom (a : Fin (d-1)) (hp : p ∈ zone) (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) :
    markDenom (timeMark a M p) ≤ 9*M^2*(1+|p.2|)^2 := by
  rw [←mark_radius_sq]
  convert pow_le_pow_left₀ (zero_le_one.trans (mark_radius_ge _))
    (mark_radius_range a hp hM hd).2 2 using 1
  ring

end Kpz.Profile.Gauge.Shear
