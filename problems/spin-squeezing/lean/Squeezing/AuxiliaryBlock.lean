module

public import Squeezing.AuxiliaryBlockResponse

@[expose] public section

/-!
# Free-energy change for many weakly tilted blocks

Suppose there are M independent copies of the same block and a
perpendicular field of strength v enters the dimensionless Boltzmann
weight. When v tends to zero with $M v^2$ tending to a finite limit,
the product partition function has a finite, nontrivial correction.
The field susceptibility in this formula is the transverse variance
of a single block from the preceding result.
-/

noncomputable section
namespace Squeezing.AuxiliaryBlock

open Layer.Thermal Filter
open scoped Topology

variable {u r w L : ℝ} {U W V M : ℕ → ℝ}

def tilted (w v : ℝ) := Real.sqrt (w^2+v^2)

def difference (n : ℕ) (u w v : ℝ) :=
  Real.log (partition n u v) - Real.log (partition n u w)

theorem free_energy (ho : Ordered u r) (hu : Tendsto U atTop (𝓝 u))
    (hw : 0 < w) (hf : Tendsto W atTop (𝓝 w)) (hv : Tendsto V atTop (𝓝 w))
    (hm : ∀ᶠ n in atTop, 0 ≤ M n)
    (hl : Tendsto (fun n => M n * (V n-W n)) atTop (𝓝 L)) :
    Tendsto (fun n => M n * difference n (U n) (W n) (V n)) atTop (𝓝 (L*response w r)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hl.mul (polarization_limit ho hu hw hf)) (hl.mul (polarization_limit ho hu hw hv))
  · filter_upwards [hm] with n hn
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (convex _ _ _ _) hn
  filter_upwards [hm] with n hn
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    rw [difference]
    linarith only [convex n (U n) (V n) (W n)]) hn

theorem tilted_limit (hw : 0 < w) (hf : Tendsto W atTop (𝓝 w)) (hv : Tendsto V atTop (𝓝 0)) :
    Tendsto (fun n => tilted (W n) (V n)) atTop (𝓝 w) := by
  have h := ((hf.pow 2).add (hv.pow 2)).sqrt
  rw [zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq hw.le] at h
  exact h

theorem tilt_energy (ho : Ordered u r) (hu : Tendsto U atTop (𝓝 u))
    (hw : 0 < w) (hf : Tendsto W atTop (𝓝 w)) (hv : Tendsto V atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, 0 ≤ M n) (hl : Tendsto (fun n => M n * V n^2) atTop (𝓝 L)) :
    Tendsto (fun n => M n * difference n (U n) (W n) (tilted (W n) (V n))) atTop
      (𝓝 (L/(2*w)*response w r)) := by
  have ht := tilted_limit hw hf hv
  apply free_energy ho hu hw hf ht hm
  have hh := hl.div (ht.add hf) (by positivity)
  rw [←two_mul] at hh
  apply hh.congr'
  filter_upwards [hf.eventually (eventually_gt_nhds hw)] with n hn
  have hp : 0 < tilted (W n) (V n) + W n := by unfold tilted; positivity
  rw [Pi.div_apply,div_eq_iff hp.ne',mul_assoc,mul_comm (_-_) (_+_),←sq_sub_sq,tilted,Real.sq_sqrt (by positivity)]
  ring

theorem product_limit (ho : Ordered u r) (hu : Tendsto U atTop (𝓝 u))
    (hw : 0 < w) (hf : Tendsto W atTop (𝓝 w)) (hv : Tendsto V atTop (𝓝 0))
    {k : ℕ → ℕ} (hl : Tendsto (fun n => (k n:ℝ) * V n^2) atTop (𝓝 L)) :
    Tendsto (fun n =>
      (partition n (U n) (tilted (W n) (V n)) / partition n (U n) (W n)) ^ k n) atTop
      (𝓝 (Real.exp (L/(2*w)*response w r))) := by
  apply (tilt_energy ho hu hw hf hv (Eventually.of_forall fun _ => Nat.cast_nonneg _) hl).rexp.congr'
  filter_upwards with n
  rw [Real.exp_nat_mul,difference,Real.exp_sub,Real.exp_log (partition_pos _ _ _),
    Real.exp_log (partition_pos _ _ _)]

end Squeezing.AuxiliaryBlock
