module

public import Quench.Response.Entropy
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Stability of a preparation under microscopic changes

Small relative entropy per unit volume is used only for the change of
preparation. Differentiability of the limiting pressure of the ordered
field excludes coexistence with different local statistics.
-/

@[expose] public section
noncomputable section
open Real Finset Filter Topology

namespace Quench.Preparation

variable {I B : Type*} [Fintype I] [Fintype B] [DistribLattice B] [DecidableEq B]

theorem relEntropy_nonneg (ν μ : Law I) (hμ : ∀ i, 0 < μ.weight i) :
    0 ≤ relEntropy ν μ := by
  simpa [pressure, moment, μ.total] using entropy_bound ν μ hμ (fun _ => 0) 0

/-- First variations at the two ends of an interpolation suffice. In the
quench application the common constant is the change in log partition
function and each error costs at most a constant times volume times
the square of the microscopic field. -/
theorem entropy_of_scores (ν μ : Law I) (hν : ∀ i, 0 < ν.weight i) (X Y : I → ℝ)
    (c e : ℝ) (h₁ : ∀ i, log (ν.weight i) - log (μ.weight i) ≤ X i - c + e)
    (h₀ : ∀ i, Y i - c - e ≤ log (ν.weight i) - log (μ.weight i)) :
    relEntropy ν μ ≤ mean ν X - mean μ Y + 2 * e := by
  have hA := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    mul_le_mul_of_nonneg_left (h₁ i) (ν.nonneg i)
  have hB := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    mul_le_mul_of_nonneg_left (show log (μ.weight i) - log (ν.weight i) ≤
      -Y i + c + e by linarith [h₀ i]) (μ.nonneg i)
  change relEntropy ν μ ≤ _ at hA
  change relEntropy μ ν ≤ _ at hB
  simp only [mul_add, mul_sub, mul_neg, sum_add_distrib, sum_sub_distrib,
    sum_neg_distrib, ← sum_mul, ν.total, μ.total, one_mul] at hA hB
  change relEntropy ν μ ≤ mean ν X - c + e at hA
  change relEntropy μ ν ≤ -mean μ Y + c + e at hB
  linarith [relEntropy_nonneg μ ν hν]

/-- Parameters of a test on two finite ensembles. The state space,
the ordered projection and the local statistic can vary with size. -/
structure Comparison where
  configurations : Type*
  [finite : Fintype configurations]
  ordered : Type*
  [size : Fintype ordered]
  [lattice : DistribLattice ordered]
  [decide : DecidableEq ordered]
  projection : configurations → ordered
  reference : Law configurations
  trial : Law configurations
  field : ordered → ℝ
  statistic : ordered → ℝ
  volume : ℝ
  pos : 0 < volume
  full : ∀ i, 0 < reference.weight i
  fkg : Associated reference projection
  modulus : Controlled field statistic

attribute [instance] Comparison.finite Comparison.size Comparison.lattice Comparison.decide

namespace Comparison

def cost (E : Comparison) : ℝ := relEntropy E.trial E.reference / E.volume

def reading (E : Comparison) (μ : Law E.configurations) : ℝ :=
  mean μ (E.statistic ∘ E.projection) / E.volume

def freeEnergy (E : Comparison) (t : ℝ) : ℝ :=
  pressure E.reference (E.field ∘ E.projection) t / E.volume

theorem bound (E : Comparison) {t : ℝ} (ht : 0 ≤ t) :
    t * |E.reading E.trial - E.reading E.reference| ≤
      E.cost + E.freeEnergy (-t) + E.freeEnergy t := by
  rw [reading, reading, ← sub_div, abs_div, abs_of_pos E.pos, ← mul_div_assoc, cost,
    freeEnergy, freeEnergy, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (E.modulus.entropy E.fkg E.full E.trial ht) E.pos.le

/-- An upper bound on the pressure near zero suffices. The pressure
itself need not have been proved to converge at nonzero arguments. -/
theorem transfer {ι : Type*} {l : Filter ι} (E : ι → Comparison)
    (entropy : Tendsto (fun i => (E i).cost) l (𝓝 0))
    {P : ℝ → ℝ} (zero : P 0 = 0) {m : ℝ} (hd : HasDerivAt P m 0)
    (upper : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, (E i).freeEnergy t < P t + ε) :
    Tendsto (fun i => (E i).reading (E i).trial - (E i).reading (E i).reference)
      l (𝓝 0) := by
  have dn : HasDerivAt (fun t => P (-t)) (-m) 0 := by
    have h' : HasDerivAt P m (-(0:ℝ)) := by simpa using hd
    simpa [Function.comp_def] using h'.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).fun_neg
  have ds : HasDerivAt (fun t => P (-t) + P t) 0 0 := by
    simpa using dn.fun_add hd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have small := ds.tendsto_slope_zero_right.eventually_lt_const
    (show (0:ℝ) < ε/2 by linarith)
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in l, (E i).freeEnergy t < P t + δ :=
    upper.filter_mono nhdsWithin_le_nhds
  have neg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.neg_def] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (continuousAt_id.neg : ContinuousAt (fun t : ℝ => -t) 0))
  obtain ⟨t,hs,hg,hn,ht⟩ := (small.and (hu.and ((neg.eventually upper).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)))).exists
  simp only [zero_add, neg_zero, zero, add_zero, sub_zero, smul_eq_mul,
    ← div_eq_inv_mul] at hs
  have h := (div_lt_iff₀ ht).mp hs
  have hp : 0 < ε*t/8 := div_pos (mul_pos hε ht) (by norm_num)
  filter_upwards [entropy.eventually_lt_const hp, hg _ hp, hn _ hp] with i he hr hl
  rw [Real.dist_eq, sub_zero]
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith [(E i).bound ht.le]

end Comparison
end Quench.Preparation
