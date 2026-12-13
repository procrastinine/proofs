import Kpz.Profile.WaveSegmentRecursion

/-!
# From infinitesimal replacements to the full variance
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} [NeZero n] {l L u y r t h : ℝ} {e : Bool}


variable {f : Pair n → ℂ} {C : ℝ}

def LocalBound (e : Bool) (f : Pair n → ℂ) (l C : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u y : ℝ, 0 ≤ u → 0 ≤ y → u+r^2+y=l →
    price e f (r^2) u y l ≤ r^2*C

lemma iterate (hf : MemLp f 2 (pairLaw n l l)) (hl : 0 ≤ l)
    (hh : 0 ≤ h) (hp : ∀ u y : ℝ, 0 ≤ u → 0 ≤ y → u+h+y=l →
      price e f h u y l ≤ h*C) (j : ℕ) (hy : 0 ≤ y) (he : j*h+y=l) :
    atSplit e f (j*h) y l ≤ j*h*C := by
  induction j generalizing y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add] at he ⊢
    subst y
    exact initial e hf hl
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at he ⊢
    have hu : 0 ≤ (j:ℝ)*h := by positivity
    apply le_trans (difference e hf hu hy hh he)
    rw [add_mul]
    exact add_le_add (ih (add_nonneg hh hy) ((add_assoc _ _ _).symm.trans he)) (hp _ _ hu hy he)

lemma one_side (hf : MemLp f 2 (pairLaw n l l)) (hl : 0 ≤ l) (hp : LocalBound e f l C) :
    loss (axisLaw n l) (axisLaw n l) f ≤ l*C := by
  apply le_trans (collapse e hf hl)
  rcases hl.eq_or_lt with he|hl
  · rw [← he,zero_mul]
    rw [← he] at hf
    exact initial e hf le_rfl
  have ht : Tendsto (fun j : ℕ => Real.sqrt (l/j)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Real.sqrt_zero] using
        ((tendsto_const_nhds (x:=l)).div_atTop tendsto_natCast_atTop_atTop).sqrt
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    exact Real.sqrt_pos.mpr (by positivity)
  obtain ⟨j,hj,hp⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually hp)).exists
  have he : (j:ℝ) * Real.sqrt (l/j)^2 = l := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hh := iterate hf hl.le (sq_nonneg _) hp j (y:=0) le_rfl ((add_zero _).trans he)
  rw [he] at hh
  exact hh

lemma two_sides (hf : MemLp f 2 (pairLaw n l l)) (hl : 0 ≤ l)
    (hp : LocalBound false f l C) (hq : LocalBound true (f ∘ Prod.swap) l C) :
    energy (pairLaw n l l) (fun p => f p - ∫ q, f q ∂pairLaw n l l) ≤ 2*l*C := by
  rw [mul_assoc,two_mul]
  exact (separate hf).trans (add_le_add (one_side hf hl hp)
    (one_side (hf.comp_measurePreserving Measure.measurePreserving_swap) hl hq))

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
