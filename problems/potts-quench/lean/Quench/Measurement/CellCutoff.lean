module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cutoffs in a thermal susceptibility

A kernel may have arbitrarily small eigenvalues on large regions. Positivity,
symmetry and a sequence of cutoffs of vanishing Dirichlet energy suffice to
detect zero modes. The second estimate is for a background whose strength
follows the cutoff. Both use a sum over the full set of ordered pairs.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Identification

variable {ι : Type*}

/-- A spatial test of finite support. -/
structure Cutoff (ι : Type*) where
  cells : Finset ι
  f : ι → ℝ
  range : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1
  outside : ∀ i ∉ cells, f i = 0

namespace Cutoff

variable (w : Cutoff ι)

theorem diff_le (i j : ι) : |w.f i - w.f j| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(w.range i).1, (w.range j).2],
    by linarith [(w.range j).1, (w.range i).2]⟩

/-- The contribution of the pair of cells to the Dirichlet energy. -/
def cost (K : ι → ι → ℝ) (p : ι × ι) : ℝ :=
  K p.1 p.2 * (w.f p.2 - w.f p.1) ^ 2

def energy (K : ι → ι → ℝ) : ℝ := ∑' p, w.cost K p

/-- The response matrix on individual cell probes need only be summable by rows. -/
def form (H : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ w.cells, ∑ j ∈ w.cells, w.f i * H i j * w.f j

/-- Pair every term with the term obtained by interchanging the two cells. -/
theorem antisym {K : ι → ι → ℝ} (hk : Summable (w.cost K))
    {g : ι × ι → ℝ} (hg : Summable g)
    (h : ∀ p : ι × ι, |g p + g p.swap| ≤ w.cost K p) :
    2 * |∑' p, g p| ≤ w.energy K := by
  have hgs : Summable (fun p => g (Prod.swap p)) :=
    (Equiv.prodComm ι ι).summable_iff.mpr hg
  have he : (∑' p, g (Prod.swap p)) = ∑' p, g p :=
    (Equiv.prodComm ι ι).tsum_eq g
  have hs := hg.add hgs
  have ha : Summable (fun p => ‖g p + g p.swap‖) := by
    simpa only [Real.norm_eq_abs] using hs.abs
  have h1 := norm_tsum_le_tsum_norm (f := fun p => g p + g p.swap) ha
  have h2 := ha.tsum_le_tsum (fun p => by simpa using h p) hk
  have he' := h1.trans h2
  rw [hg.tsum_add hgs, he, Real.norm_eq_abs, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he'
  exact he'

/-- A finite number of absolutely summable rows can be summed on the product. -/
theorem sum_rows {g : ι × ι → ℝ} (hr : ∀ i, Summable fun j => g (i, j))
    (hs : ∀ i ∉ w.cells, ∀ j, g (i,j) = 0) :
    Summable g ∧ (∑' p, g p) = ∑ i ∈ w.cells, ∑' j, g (i,j) := by
  have hg : Summable g := by
    rw [← summable_abs_iff]
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2 ⟨fun i => (hr i).abs, ?_⟩
    refine summable_of_ne_finset_zero (s := w.cells) fun i hi => ?_
    simp [hs i hi]
  refine ⟨hg, hg.tsum_prod.trans ?_⟩
  exact tsum_eq_sum (fun i hi => by simp [hs i hi])

theorem summable_delta (h : ι → ℝ) (hh : Summable h) (i : ι) :
    Summable fun j => h j * (w.f j - w.f i) := by
  refine Summable.of_norm_bounded hh.abs fun j => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (w.diff_le j i)

/-- The error made by replacing a row sum by the quadratic form has two
powers of the cutoff difference, even when the response varies spatially. -/
theorem cancellation {K D : ι → ι → ℝ} (hk : Summable (w.cost K))
    (hr : ∀ i, Summable (D i))
    (hd : ∀ i ∉ w.cells, ∀ j, D i j = 0)
    (hl : ∀ i j, |D i j - D j i| ≤ K i j * |w.f j - w.f i|) :
    2 * |∑ i ∈ w.cells, ∑' j, D i j * (w.f j - w.f i)| ≤ w.energy K := by
  let g : ι × ι → ℝ := fun p => D p.1 p.2 * (w.f p.2 - w.f p.1)
  obtain ⟨hg, hge⟩ := w.sum_rows (g := g)
    (fun i => w.summable_delta (D i) (hr i) i)
    (fun i hi j => by simp [g, hd i hi])
  rw [← hge]
  refine w.antisym hk hg ?_
  rintro ⟨i,j⟩
  change |D i j * (w.f j - w.f i) + D j i * (w.f i - w.f j)| ≤
    K i j * (w.f j - w.f i) ^ 2
  rw [show D i j * (w.f j - w.f i) + D j i * (w.f i - w.f j) =
    (D i j - D j i) * (w.f j - w.f i) by ring, abs_mul]
  simpa [mul_assoc, ← sq, sq_abs] using
    mul_le_mul_of_nonneg_right (hl i j) (abs_nonneg (w.f j - w.f i))

end Cutoff

end Quench.Identification
