import Kpz.ThermalCurrent.Observed
import Kpz.ThermalState.MarkCurrent

/-!
# Summing a finite-interval expansion at the marked bond

The Fourier phase can be replaced by one on a marked interval at
a cost controlled by the second width moment. The cubic remainder
of the interval expansion is paid from the third width moment.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block Kpz.ThermalTransport ScalarBlock

theorem endpoint_phase (m : Mark) (k : ℝ) :
    ‖ph k (Mark.endpoint m) - 1‖ ≤ |k| * Mark.width m := by
  rw [norm_sub_rev, show Mark.endpoint m = ((Mark.right m + 1 : ℕ):ℤ) by
    simp [Mark.endpoint], ph_nat]
  exact (phase_bound _ _).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by unfold Mark.width; omega)) (abs_nonneg _))

variable [NeZero d] {η : Bond d} {β : ℝ} {q : One d}

theorem marked_error (η : Bond d) (β : ℝ) (X : Obs d 2)
    {B P T : ∀ n, Obs d n} {A C : ℝ} {a b : ℂ}
    (hB : ∀ n, ‖B n‖ ≤ A * (n:ℝ)^1)
    (hr : ∀ n, ‖B n - a • P n - b • T n‖ ≤ C * (n:ℝ)^3)
    (k : ℝ) (m : Mark) :
    ‖ph k (Mark.endpoint m) * markedPair η β X B m - a * markedPair η β X P m -
      b * markedPair η β X T m‖ ≤
      |k| * (‖X‖*A) * (Mark.width m:ℝ)^2 + ‖X‖*C * (Mark.width m:ℝ)^3 := by
  have he : ‖markedPair η β X B m - a * markedPair η β X P m -
      b * markedPair η β X T m‖ ≤ (‖X‖*C) * (Mark.width m:ℝ)^3 := by
    have hh := markedPair_norm η β X (B := fun n => B n - a • P n - b • T n) hr m
    simpa only [markedPair, Matrix.mul_sub, mul_smul_comm, ntr_smul, ntr_sub] using hh
  rw [show ph k (Mark.endpoint m) * markedPair η β X B m =
    (ph k (Mark.endpoint m)-1) * markedPair η β X B m + markedPair η β X B m
    by ring, add_sub_assoc, add_sub_assoc]
  refine (norm_add_le ..).trans (add_le_add ?_ he)
  rw [norm_mul]
  refine (mul_le_mul (endpoint_phase m k) (markedPair_norm η β X hB m)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem marked_average (η : Bond d) (β : ℝ) (X : Obs d 2) (L : Law)
    {B P T : ∀ n, Obs d n} {A C k : ℝ} {a b J f : ℂ}
    (hB : ∀ n, ‖B n‖ ≤ A * (n:ℝ)^1)
    (hr : ∀ n, ‖B n - a • P n - b • T n‖ ≤ C * (n:ℝ)^3)
    (hp : HasSum (fun m => (L.mark m:ℂ) * markedPair η β X P m) 0)
    (ht : HasSum (fun m => (L.mark m:ℂ) * markedPair η β X T m) J)
    (hf : HasSum (fun m => ph k (Mark.endpoint m) *
      ((L.mark m:ℂ) * markedPair η β X B m)) f) :
    ‖f - b * J‖ ≤
      |k| * (‖X‖*A) * L.widthMoment 2 + ‖X‖*C * L.widthMoment 3 := by
  have hh := (hf.sub (hp.mul_left a)).sub (ht.mul_left b)
  rw [mul_zero,sub_zero] at hh
  refine hh.norm_le_of_bounded
    ((((L.mark_moment 2).hasSum).mul_left (|k| * (‖X‖*A))).add
      (((L.mark_moment 3).hasSum).mul_left (‖X‖*C))) fun m => ?_
  rw [show ph k (Mark.endpoint m) * ((L.mark m:ℂ) * markedPair η β X B m) -
    a * ((L.mark m:ℂ) * markedPair η β X P m) -
    b * ((L.mark m:ℂ) * markedPair η β X T m) =
    (L.mark m:ℂ) * (ph k (Mark.endpoint m) * markedPair η β X B m -
    a * markedPair η β X P m - b * markedPair η β X T m) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (L.mark_pos _)]
  exact (mul_le_mul_of_nonneg_left (marked_error η β X hB hr k m)
    (L.mark_pos m).le).trans_eq (by ring)

theorem current_eval [Nonempty α] (g : GibbsLimit η β) (hq : qᴴ = q)
    (hp : 0 < g.susceptibility q) (R : Gate α d) (Q : Matrix α α ℂ)
    (L : Law) (k : ℝ) :
    HasSum (fun m => ph k (Mark.endpoint m) * ((L.mark m:ℂ) *
      markedPair η β (η.jcur2 q) (fun n => ptrA (registerSweep R Q n)) m))
      (currentFunctional g q R Q L k 1 * (g.susceptibility q:ℂ)) := by
  let M := (Insertion.current (η.jcur2 q)).kernel η β R Q (g.susceptibility q) L
  have hh := (M.fourier_eval k 1).mul_right (g.susceptibility q:ℂ)
  refine hh.congr_fun fun m => ?_
  have hn : (g.susceptibility q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  unfold M Insertion.kernel
  rw [Law.carrier_apply, Insertion.current_full, Bond.jcur2_conjTranspose hq, mul_one,
    mul_assoc, mul_assoc, div_mul_cancel₀ _ hn]
  rfl

end Kpz.ThermalCurrent
