import Kpz.ThermalState.MarkExtension

/-!
# The bond law on arbitrary local matrices

If the marked block ends at the first site, sample one more block.
The resulting experiment exposes precisely the complete blocks
meeting the bond. The positive functional for each outcome has an
independent Gibbs continuation on the right.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

namespace Mark

variable (η : Bond d) (β : ℝ)

def expectation (m : Mark) (A : Obs d n) :=
  start η β (segment η β m) (left m) A

theorem margin (m : Mark) : left m ≤ (segment η β m).len := by
  rw [length]; exact (Nat.le_add_right _ _).trans (bounds m)

theorem expectation_norm (m : Mark) (A : Obs d n) : ‖expectation η β m A‖ ≤ ‖A‖ :=
  start_norm η β _ (margin _ _ _) _

theorem expectation_nonnegative (m : Mark) {A : Obs d n} (ha : 0 ≤ A) :
    0 ≤ expectation η β m A := start_nonnegative η β _ (margin _ _ _) ha

theorem expectation_normalized (m : Mark) (n : ℕ) :
    expectation η β m (1 : Obs d n) = 1 := start_normalized η β _ (margin _ _ _) _

theorem expectation_full (m : Mark) (A : Obs d n) (hA : left m+n ≤ width m) :
    expectation η β m A = ntr (matrix η β m * padL d 0 (width m) (left m) n A) := by
  have h (P : Segment d) (k : ℕ) (he : P.len = k) (h : left m+n ≤ k) :
      start η β P (left m) A = ntr (P.atLength k * padL d 0 k (left m) n A) := by
    subst k; simpa [Segment.atLength] using start_full η β P h A
  exact h _ _ (length η β m) hA

end Mark

/-- Recover the sum over bond marks by splitting the last-site
case of a site mark into a whole distribution on second blocks. -/
theorem combine_marks {f : Mark → ℂ} {g : ℕ × ℕ → ℂ} {z : ℂ}
    (hs : Summable f) (hg : HasSum g z)
    (hl : ∀ i j, f (.inl (i,j)) = g (i,j+1))
    (hr : ∀ i, HasSum (fun j => f (.inr (i,j))) (g (i,0))) : HasSum f z := by
  have ha := hs.comp_injective (i := Sum.inl) Sum.inl_injective
  have hb := hs.comp_injective (i := Sum.inr) Sum.inr_injective
  have h : HasSum (g ∘ splitLast) (∑' m, f m) := by
    rw [Summable.tsum_sum ha hb]
    refine HasSum.sum (ha.hasSum.congr_fun ?_) (hb.hasSum.prod_fiberwise hr)
    rintro ⟨i,j⟩
    exact (hl i j).symm
  exact hs.hasSum_iff.mpr (h.unique (splitLast.hasSum_iff.mpr hg))

/-- A positive decomposition into the complete blocks at the first
bond of the observable, followed by an independent Gibbs half-line. -/
theorem stationary_mark (η : Bond d) (β : ℝ) (S : Scale (Z η β)) (A : Obs d (n+1)) :
    HasSum (fun m => ((law η β S).mark m:ℂ) * Mark.expectation η β m A) (bulkValue η β A) := by
  let L := law η β S
  refine combine_marks ?_ (stationary_first η β S A) ?_ ?_
  · refine Summable.of_norm_bounded (L.mark_summable.mul_right ‖A‖) fun m => ?_
    rw [norm_mul, Complex.norm_of_nonneg (L.mark_pos m).le]
    exact mul_le_mul_of_nonneg_left (Mark.expectation_norm _ _ _ _) (L.mark_pos _).le
  · intro i j
    change (L.c * L.w (i+j+1):ℝ) * (start η β (interval η β (i+j+1)) i A) =
      (L.c * L.w (i+(j+1)):ℝ) * start η β (interval η β (i+(j+1))) i A
    rw [Nat.add_assoc]
  · intro i
    have he := (start_step η β S (interval η β i) (l := i) (Nat.le_succ i) A).mul_left
      (((L.c * L.w i:ℝ):ℂ))
    refine he.congr_fun fun j => ?_
    simp only [Law.mark_crossing, Mark.expectation, Mark.segment, Mark.left, Sum.elim_inr,
      Complex.ofReal_mul, L, mul_assoc]

end Kpz.ThermalState.Block
