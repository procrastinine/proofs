import Kpz.ThermalState.MarkEarly
import Kpz.ThermalCurrent.MarkedSeries

/-!
# Delayed continuation from a complete marked segment

Once the register has reached the right endpoint, the remainder
of the interval is an independent free suffix. The coefficient of
its response includes the full stationary probability of the mark.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

open Kpz.ThermalCurrent

namespace Law
variable (L : Law) {C D : ℝ} {k p : ℕ} {A : Mark → ℂ} {B : Mark → ℤ → ℂ}

theorem mark_abs (ha : ∀ m, ‖A m‖ ≤ C * (Mark.width m:ℝ)^k) :
    Summable (fun m => ‖(L.mark m:ℂ) * A m‖) ∧
      (∑' m, ‖(L.mark m:ℂ) * A m‖) ≤ C * L.widthMoment k := by
  have h (m : Mark) : ‖(L.mark m:ℂ) * A m‖ ≤ C * (L.mark m * (Mark.width m:ℝ)^k) := by
    rw [norm_mul, Complex.norm_of_nonneg (L.mark_pos _).le, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (ha _) (L.mark_pos _).le
  have hs := (L.mark_moment k).mul_left C
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs
  rw [widthMoment, ← tsum_mul_left]
  exact ⟨ht,ht.tsum_le_tsum h hs⟩

/-- Weighted coefficient acting by multiplication on the suffix response. -/
def carrier (A : Mark → ℂ) (ha : ∀ m, ‖A m‖ ≤ C * (Mark.width m:ℝ)^k) :
    Marked Mark ℂ where
  right := Mark.endpoint
  L m := ((L.mark m:ℂ) * A m) • (1 : ℂ →L[ℂ] ℂ)
  absolute := by
    simpa only [norm_smul, norm_one, mul_one] using (L.mark_abs ha).1

variable (ha : ∀ m, ‖A m‖ ≤ C * (Mark.width m:ℝ)^k)

theorem carrier_bound :
    (∑' m, ‖(L.carrier A ha).L m‖) ≤ C * L.widthMoment k := by
  simpa only [carrier, norm_smul, norm_one, mul_one] using (L.mark_abs ha).2

theorem carrier_apply (m : Mark) (z : ℂ) :
    (L.carrier A ha).L m z = (L.mark m:ℂ) * A m * z := rfl

theorem carrier_entry (Y : ℕ → ℂ) (m : Mark) (n : ℤ) :
    (L.carrier A ha).entry Y m n =
      (L.mark m:ℂ) * (A m * delayed (Mark.endpoint m) Y n) := by
  simp [Marked.entry, carrier, delayed, apply_ite ((A m) * ·),
    apply_ite ((L.mark m:ℂ) * ·), mul_assoc]

/-- Value of an individual marked sample at separation n. -/
def sample (A : Mark → ℂ) (B : Mark → ℤ → ℂ) (Y : ℕ → ℂ) (m : Mark) (n : ℤ) :=
  Mark.short B m n + A m * delayed (Mark.endpoint m) Y n

theorem signal_split (hd : 0 ≤ D) (hb : ∀ m n, -(Mark.left m:ℤ) ≤ n → n < Mark.endpoint m →
    ‖B m n‖ ≤ D * (Mark.width m:ℝ)^p) {Y : ℕ → ℂ} (hy : ∀ n, ‖Y n‖ ≤ 1) (n : ℤ) :
    (∑' m, (L.mark m:ℂ) * sample A B Y m n) = L.early B n + (L.carrier A ha).signal Y n := by
  have h (m : Mark) : ‖A m * delayed (Mark.endpoint m) Y n‖ ≤ C * (Mark.width m:ℝ)^k := by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (ha m)
    unfold delayed
    split
    · exact hy _
    · simp
  have hs : Summable (fun m => (L.mark m:ℂ) * Mark.short B m n) :=
    ((L.short_pairs hd hb).prod_symm.prod_factor n).of_norm
  simp_rw [sample, mul_add, Marked.signal, L.carrier_entry]
  exact hs.tsum_add (L.mark_abs h).1.of_norm

end Law
end Kpz.ThermalState.Block
