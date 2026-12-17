import Kpz.ThermalState.FusionInfinity

/-!
# Counting denominator factors in the Green function
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def reciprocal (e : Bool) (v : ℂ) : ScalarField := fun n z => (lineFactor e n z + v)⁻¹

lemma factor_bound (e : Bool) (v : ℂ) :
    Large fun n z => lineFactor e n z + v ≠ 0 ∧
      ‖reciprocal e v n z‖ * room n z ≤ 2 := by
  refine (Large.at_least (2*‖v‖ + 1)).mono fun n z h => ?_
  have hs := norm_sub_le (lineFactor e n z + v) v
  rw [add_sub_cancel_right] at hs
  have ht : 0 < ‖lineFactor e n z + v‖ := by
    linarith [room_le e n z,norm_nonneg v]
  refine ⟨norm_pos_iff.mp ht,?_⟩
  rw [reciprocal,norm_inv,inv_mul_le_iff₀ ht]
  linarith [room_le e n z]

/-- Finite sums of products with exactly k denominator factors away
from the poles. Equalities at removable singularities are immaterial. -/
inductive Fraction : ℕ → ScalarField → Prop
  | zero (k) : Fraction k 0
  | const (c : ℂ) : Fraction 0 (fun _ _ => c)
  | inv (e : Bool) (v : ℂ) : Fraction 1 (reciprocal e v)
  | add {k f g} : Fraction k f → Fraction k g → Fraction k (f+g)
  | mul {k l f g} : Fraction k f → Fraction l g → Fraction (k+l) (f*g)
  | congr {k f g} : Fraction k f → (Large fun n z => f n z = g n z) → Fraction k g

namespace Fraction

variable {k : ℕ} {f g : ScalarField}

lemma smul (h : Fraction k f) (c : ℂ) : Fraction k (c • f) := by
  have hc := (const c).mul h
  rw [zero_add] at hc
  exact hc

lemma sub (h : Fraction k f) (hg : Fraction k g) : Fraction k (f-g) := by
  simpa [sub_eq_add_neg] using h.add (hg.smul (-1))

lemma bound (hf : Fraction k f) :
    ∃ C : ℝ, 0 ≤ C ∧ Large fun n z =>
      DifferentiableAt ℂ (f n) z ∧ ‖f n z‖ * room n z ^ k ≤ C := by
  induction hf with
  | zero k =>
    exact ⟨0,le_rfl,Large.of_forall fun _ _ => by simp⟩
  | const c =>
    exact ⟨‖c‖,norm_nonneg _,Large.of_forall fun _ _ => by simp⟩
  | inv e v =>
    refine ⟨2,by norm_num,(factor_bound e v).mono fun n z h => ⟨?_,by simpa using h.2⟩⟩
    refine DifferentiableAt.inv (h := fun w => lineFactor e n w + v) ?_ h.1
    unfold lineFactor
    fun_prop
  | add _ _ ih jh =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD,hd⟩ := jh
    refine ⟨C+D,add_nonneg hC hD,(hc.and hd).mono fun n z ⟨hj,hk⟩ =>
      ⟨hj.1.add hk.1,?_⟩⟩
    simp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (room_nonneg _ _) _)).trans
      (by rw [add_mul]; exact add_le_add hj.2 hk.2)
  | mul _ _ ih jh =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD,hd⟩ := jh
    refine ⟨C*D,mul_nonneg hC hD,(hc.and hd).mono fun n z ⟨hj,hk⟩ =>
      ⟨hj.1.mul hk.1,?_⟩⟩
    rw [Pi.mul_apply,Pi.mul_apply,norm_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul hj.2 hk.2 (mul_nonneg (norm_nonneg _) (pow_nonneg (room_nonneg _ _) _)) hC
  | @congr k f g _ he ih =>
    obtain ⟨C,hC,hc⟩ := ih
    refine ⟨C,hC,(hc.and he.locally).mono fun n z ⟨hn,he⟩ => ?_⟩
    have he : f n =ᶠ[𝓝 z] g n := he
    exact ⟨hn.1.congr_of_eventuallyEq he.symm,by rw [←he.self_of_nhds]; exact hn.2⟩

end Fraction

end Kpz.ThermalState.Fusion
