import Kpz.Profile.ScatterGaugeWeights
import Kpz.Profile.ScatterGaugePreserving

/-!
# Differential equation of a rotating word

Differentiating a transformed plane introduces the commutator with
its suffix. The derivative of the width contributes the scalar speed.
Together they give the velocity for a slice of independent spins.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter

variable {d ι κ : Type} [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq ι]
  [Fintype ι] [Fintype κ] (a : ι → RowLabel) {L : List ι}
  (ν : ι → Measure (Plane d)) [∀ i, IsProbabilityMeasure (ν i)]

lemma after_twice (hl : L.Nodup) {i j : ι} (hj : j ∈ after i L) :
    after j (after i L) = after j L := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    rw [after] at hj ⊢
    by_cases hi : i = k
    · rw [ite_eq_left hi] at hj ⊢
      have he : j ≠ k := fun e => (List.nodup_cons.mp hl).1 (e ▸ hj)
      rw [after,ite_eq_right he]
    · rw [ite_eq_right hi] at hj ⊢
      have he : j ≠ k := fun e => (List.nodup_cons.mp hl).1 (e ▸ after_mem hj)
      rw [after,ite_eq_right he]
      exact ih hl.of_cons hj

def spinsAt (L : List ι) (s : ℝ) (p : ι → Plane d) (j : ι) :=
  spin (ν j) (moved (a j) s) (twist a L s p j)

lemma spinsAt_continuous (L : List ι) :
    Continuous (Function.uncurry (spinsAt a ν L)) := by
  refine continuous_pi fun i => ?_
  have hp : Continuous (fun z : ℝ × (ι → Plane d) => (twist a L z.1 z.2 i).val) :=
    ((continuous_apply i).comp (twist_continuous (d := d) a L)).subtype_val
  simp only [Function.uncurry,spinsAt,spin]
  exact ((moved_continuous_r (a i)).comp continuous_fst).smul
    ((hp.sub continuous_const).const_smul Complex.I)

lemma turn_angular (hν : Invariant ν) (hl : L.Nodup) (i : ι) (s : ℝ) (p : ι → Plane d)
    (H : Matrix d d ℂ) :
    turn H (angularSum a (after i L) s p) =
      turn H (mix (inList (after i L)) (spinsAt a ν L s p)) := by
  have hm := after_nodup i hl
  rw [angularSum,← mix_inList hm,turn_mix,turn_mix,mix,mix]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j ∈ after i L
  · rw [turn_skew _ (hν j),spinsAt,twist,after_twice hl hj]
    rfl
  simp [inList,hj]

lemma spinsAt_deriv (hν : Invariant ν) (hl : L.Nodup) (i : ι) (s : ℝ) (p : ι → Plane d) :
    HasDerivAt (fun t => spinsAt a ν L t p i)
      (turn (spinsAt a ν L s p i) (mix (inList (after i L)) (spinsAt a ν L s p)) +
        (-2*(moved (a i) s).v) • spinsAt a ν L s p i) s := by
  have hd := (width_deriv (a i) s).fun_smul (((twist_deriv a hl s p i).sub_const
    (meanPlane (ν i))).const_smul Complex.I)
  rw [← turn_angular a ν hν hl]
  change HasDerivAt _ (turn (spin _ _ _) _ + _) _
  rw [turn_spin _ (hν i)]
  simp only [spinsAt,spin]
  rw [smul_smul (-2*(moved (a i) s).v)]
  exact hd

theorem slice_deriv (hν : Invariant ν) {g : κ → ι} {w : ι → ℝ} (h : CutWeights L g w)
    {R : ℝ} (hr : 0 < R) (i : κ) (s : ℝ) (p : ι → Plane d) :
    HasDerivAt (fun t => R⁻¹ • spinsAt a ν L t p (g i))
      (velocity R (coeffs L g w) (fun j => -2*(moved (a (g j)) s).v)
        (mix w (spinsAt a ν L s p)) (fun j => R⁻¹ • spinsAt a ν L s p (g j)) i) s := by
  have hd := (spinsAt_deriv a ν hν h.nodup (g i) s p).const_smul R⁻¹
  rw [h.velocity_eq hr,turn_smul,smul_comm _ R⁻¹,← smul_add]
  exact hd

end Kpz.Profile.Gauge
