module

public import Quench.Measurement.CellFluctuation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# A uniform lower bound for thermal susceptibility

Disjoint intervals have orthogonal fluctuations once their end paths
are fixed. Overlapping intervals are allowed here. Each interval
intersects only a bounded number of the others, which controls the
cost of summing all shifts of a block decomposition.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Discrimination


open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {u : Ω → ℝ}

theorem pair_le_average {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    2 * pair μ f g ≤ pair μ f f + pair μ g g := by
  have h := pair_nonneg μ (f-g)
  rw [pair_sub hf hg (hf.sub hg), pair_comm μ f, pair_comm μ g, pair_sub hf hg hf,
    pair_sub hf hg hg, pair_comm μ g f] at h
  linarith

variable [Fintype ι]

/-- Control the sum of the test variances by a bound on the overlap
degree. This also works for nonperiodic collections of intervals. -/
theorem sparse_second (R : ι → ι → Prop) [DecidableRel R]
    (hs : ∀ i j, R i j → R j i) {K : ℝ}
    (hb : ∀ i, ((univ.filter (R i)).card : ℝ) ≤ K)
    {q : ι → Ω → ℝ} (hq : ∀ i, MemLp (q i) 2 μ)
    (ho : ∀ i j, ¬R i j → pair μ (q i) (q j) = 0) :
    pair μ (fun x => ∑ i, q i x) (fun x => ∑ i, q i x) ≤
       K * ∑ i, pair μ (q i) (q i) := by
  let a (i : ι) := pair μ (q i) (q i)
  let A (i j : ι) := if R i j then a i else 0
  have hij (i j : ι) : 2 * pair μ (q i) (q j) ≤ A i j + A j i := by
    by_cases h : R i j
    · simpa [A, h, hs i j h] using pair_le_average (hq i) (hq j)
    · have hn : ¬R j i := fun h' => h (hs _ _ h')
      simp [A, h, hn, ho i j h]
  have hh := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hij i j
  simp only [sum_add_distrib, ← mul_sum] at hh
  rw [sum_comm (f := fun i j => A j i)] at hh
  have bound : ∑ i, ∑ j, A i j ≤ K * ∑ i, a i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simp only [A, ← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (pair_nonneg _ _)
  have eq : pair μ (fun x => ∑ i, q i x) (fun x => ∑ i, q i x) =
      ∑ i, ∑ j, pair μ (q i) (q j) := by
    have ht := memLp_finsetSum univ (fun i _ => hq i)
    rw [pair_sum univ (fun i _ => hq i) ht]
    apply sum_congr rfl
    intro i _
    rw [pair_comm, pair_sum univ (fun j _ => hq j) (hq i)]
    exact sum_congr rfl fun j _ => pair_comm _ _ _
  rw [eq]
  change _ ≤ K * ∑ i, a i
  linarith

/-- For each window the complement of that window's contribution to the
total belongs to the exterior. This gives an exact covariance identity. -/
theorem sum_fluct_le [IsFiniteMeasure μ] (R : ι → ι → Prop) [DecidableRel R]
    (hs : ∀ i j, R i j → R j i) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i, ((univ.filter (R i)).card : ℝ) ≤ K)
    (hu : MemLp u 2 μ) {f : ι → Ω → ℝ} {m : ι → MeasurableSpace Ω}
    (hm : ∀ i, m i ≤ mΩ) (hf : ∀ i, MemLp (f i) 2 μ)
    (ht : ∀ i, StronglyMeasurable[m i] (u - f i))
    (ho : ∀ i j, ¬R i j → StronglyMeasurable[m i] (fluct μ (m j) (f j))) :
    ∑ i, pair μ (fluct μ (m i) (f i)) (fluct μ (m i) (f i)) ≤ K * pair μ u u := by
  let q i := fluct μ (m i) (f i)
  let s := ∑ i, pair μ (q i) (q i)
  have hq (i : ι) : MemLp (q i) 2 μ := fluct_mem _ (hf i)
  have h := sparse_second R hs hb hq
    (fun i j hij => fluct_orthogonal (hm i) (hf i) (hq j) (ho i j hij))
  have he : pair μ (fun x => ∑ i, q i x) u = s := by
    rw [pair_sum univ (fun i _ => hq i) hu]
    exact sum_congr rfl fun i _ => fluct_total (hm i) (hf i) hu (ht i)
  have hc := (pair_cauchy (memLp_finsetSum univ (fun i _ => hq i)) hu).trans
    (mul_le_mul_of_nonneg_right h (pair_nonneg _ _))
  rw [he] at hc
  change s ≤ K * pair μ u u
  rcases le_or_gt s 0 with h0|h0
  · exact h0.trans (mul_nonneg hK (pair_nonneg _ _))
  apply (mul_le_mul_iff_right₀ h0).mp
  rw [← sq]
  exact hc.trans_eq (by change K * s * pair μ u u = _; ring)


/-- Reweight all windows and exploit orthogonality of the nonoverlapping
residuals. In this normalization the coefficient of the lower bound
depends on the reference gap, the boundary cost, moments and overlap.
It is independent of the size of the space and of the number of windows. -/
theorem window_variance [IsFiniteMeasure μ] (R : ι → ι → Prop) [DecidableRel R]
    (hs : ∀ i j, R i j → R j i) {K C c b : ℝ} (hK : 0 < K) (hC : 0 < C) (hc : b < c)
    (hb : ∀ i, ((univ.filter (R i)).card : ℝ) ≤ K)
    {ν : ι → Measure Ω} [∀ i, IsFiniteMeasure (ν i)]
    {f d : ι → Ω → ℝ} {w B : ι → ℝ} {m : ι → MeasurableSpace Ω}
    (hB : ∑ i, B i ≤ b * ∑ i, w i)
    (h : ∀ i, Block μ (ν i) (m i) (f i) (d i) (w i) (B i) c C)
    (hu : MemLp u 2 μ)
    (ht : ∀ i, StronglyMeasurable[m i] (u - f i))
    (ho : ∀ i j, ¬R i j → StronglyMeasurable[m i] (fluct μ (m j) (f j))) :
    (c-b)^2 / (K*C) * ∑ i, w i ≤ pair μ u u := by
  let a (i : ι) := pair μ (fluct μ (m i) (f i)) (fluct μ (m i) (f i))
  have hw (i : ι) := (h i).natWeight
  have hW : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have ht' : (c-b) * ∑ i, w i ≤ ∑ i, Real.sqrt (a i) * Real.sqrt (C*w i) := by
    calc
      _ ≤ ∑ i, (c*w i - B i) := by rw [sub_mul, sum_sub_distrib, mul_sum]; linarith
      _ ≤ _ := sum_le_sum fun i _ => (h i).reweight hC.le
  have hA : ∑ i, a i ≤ K * pair μ u u :=
    sum_fluct_le R hs hK.le hb hu (fun i => (h i).subspace) (fun i => (h i).localTilt)
      ht ho
  have hh := (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hc.le) hW) ht' 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (a i))
      (fun i => Real.sqrt (C*w i)))
  have ha (i : ι) : 0 ≤ a i := pair_nonneg _ _
  have hwC (i : ι) := mul_nonneg hC.le (hw i)
  simp only [Real.sq_sqrt (ha _), Real.sq_sqrt (hwC _), ← mul_sum] at hh
  have hl := hh.trans (mul_le_mul_of_nonneg_right hA (mul_nonneg hC.le hW))
  rcases eq_or_lt_of_le hW with hz|hz
  · rw [← hz, mul_zero]
    exact pair_nonneg _ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hK hC)]
  apply (mul_le_mul_iff_left₀ hz).mp
  exact (le_of_eq (by ring : (c-b)^2 * (∑ i, w i) * (∑ i, w i) =
    ((c-b) * ∑ i, w i)^2)).trans (hl.trans_eq (by ring))

end Quench.Discrimination
end
