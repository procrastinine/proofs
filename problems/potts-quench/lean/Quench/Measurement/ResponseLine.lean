module

public import Quench.Measurement.CellCutoff
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# An invisible change along the segment of two preparations

Test the integrated susceptibility against finite cutoffs of the change in the
source. Positivity on subintervals and a small Dirichlet energy propagate the
equality of the two endpoint readings to every point of the real line.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Identification

variable {ι : Type*}

def Pos (H : ι → ι → ℝ) : Prop :=
  ∀ (s : Finset ι) (g : ι → ℝ), 0 ≤ ∑ i ∈ s, ∑ j ∈ s, g i * H i j * g j

namespace Cutoff

variable (w : Cutoff ι)

theorem row (H : ι → ι → ℝ) (i : ι) :
    (∑' j, H i j * w.f j) = ∑ j ∈ w.cells, H i j * w.f j :=
  tsum_eq_sum fun j hj => by simp [w.outside j hj]

theorem cauchy {H : ι → ι → ℝ} (hs : ∀ i j, H i j = H j i) (hp : Pos H) (i : ι)
    (hi : i ∈ w.cells) :
    (∑' j, H i j * w.f j)^2 ≤ H i i * w.form H := by
  classical
  rw [w.row]
  have hquad (a : ℝ) :
      0 ≤ H i i * (a * a) + (2 * ∑ j ∈ w.cells, H i j * w.f j) * a + w.form H := by
    have h := hp w.cells (fun j => w.f j + if j = i then a else 0)
    have he (j k : ι) :
        (w.f j + if j = i then a else 0) * H j k *
          (w.f k + if k = i then a else 0) =
        w.f j * H j k * w.f k + (if j = i then a * (H i k * w.f k) else 0) +
        (if k = i then a * (H i j * w.f j) else 0) +
        (if j = i ∧ k = i then H i i * (a * a) else 0) := by
      by_cases hj : j = i
      · subst j
        by_cases hk : k = i <;> simp [hk] <;> ring
      · by_cases hk : k = i
        · subst k
          simp [hj, hs j i]
          ring
        · simp [hj, hk]
    simp_rw [he, sum_add_distrib] at h
    simp only [ite_and, ← ite_sum_zero, sum_ite_eq', hi, ite_true, ← mul_sum] at h
    unfold form
    linarith
  have h := discrim_le_zero hquad
  unfold discrim at h
  nlinarith

theorem form_le {H K : ι → ι → ℝ} (hr : ∀ i, Summable (H i))
    (hs : ∀ i j, H i j = H j i) (hz : ∀ i, ∑' j, H i j = 0)
    (hl : ∀ i j, |H i j| ≤ K i j) (hk : Summable (w.cost K)) :
    2 * |w.form H| ≤ w.energy K := by
  have h := w.cancellation (D := fun i j => w.f i * H i j) hk
    (fun i => (hr i).mul_left _)
    (fun i hi j => by simp [w.outside i hi]) (fun i j => by
      rw [← hs i j, ← sub_mul, abs_mul, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hl i j) (abs_nonneg _))
  have he (i : ι) :
      (∑' j, w.f i * H i j * (w.f j - w.f i)) =
        ∑ j ∈ w.cells, w.f i * H i j * w.f j := by
    have hz' : Summable (fun j => w.f i * H i j * w.f j) :=
      summable_of_ne_finset_zero (s := w.cells) fun j hj => by simp [w.outside j hj]
    simp_rw [mul_sub]
    rw [hz'.tsum_sub (((hr i).mul_left _).mul_right _), tsum_mul_right, tsum_mul_left, hz i,
      mul_zero, zero_mul, sub_zero]
    exact tsum_eq_sum fun j hj => by simp [w.outside j hj]
  simp_rw [he] at h
  exact h

end Cutoff

/-- A family of cutoffs exhausting the graph with small Dirichlet cost. -/
structure Exhaustion (ι : Type*) (K : ι → ι → ℝ) where
  w : ℕ → Cutoff ι
  covers : ∀ i, Tendsto (fun n => (w n).f i) atTop (𝓝 1)
  summable : ∀ n, Summable ((w n).cost K)
  small : Tendsto (fun n => (w n).energy K) atTop (𝓝 0)


namespace Exhaustion

variable {K : ι → ι → ℝ} (u : Exhaustion ι K)

theorem row_limit (i : ι) {H : ι → ι → ℝ} (hr : Summable (H i)) :
    Tendsto (fun n => ∑' j, H i j * (u.w n).f j) atTop (𝓝 (∑' j, H i j)) := by
  refine tendsto_tsum_of_dominated_convergence hr.abs ?_ (Eventually.of_forall ?_)
  · intro j
    simpa using (u.covers j).const_mul (H i j)
  · intro n j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((u.w n).range j).1]
    exact mul_le_of_le_one_right (abs_nonneg _) ((u.w n).range j).2

/-- If a change is invisible for the integrated response, every smaller
positive part of that response also annihilates the change. -/
theorem part_vanishes (u : Exhaustion ι K) {H P : ι → ι → ℝ}
    (hr : ∀ i, Summable (H i)) (hs : ∀ i j, H i j = H j i)
    (hz : ∀ i, ∑' j, H i j = 0) (hl : ∀ i j, |H i j| ≤ K i j)
    (pr : ∀ i, Summable (P i)) (ps : ∀ i j, P i j = P j i)
    (pp : Pos P) (hp : Pos fun i j => H i j - P i j) (i : ι) :
    ∑' j, P i j = 0 := by
  have p0 (n : ℕ) : 0 ≤ (u.w n).form P := pp _ _
  have ple (n : ℕ) : (u.w n).form P ≤ (u.w n).energy K := by
    have h := hp (u.w n).cells (u.w n).f
    simp_rw [mul_sub, sub_mul, sum_sub_distrib] at h
    have hz' : (u.w n).form P ≤ (u.w n).form H := sub_nonneg.mp h
    have he := (u.w n).form_le hr hs hz hl (u.summable n)
    linarith [p0 n, le_abs_self ((u.w n).form H)]
  have pt := squeeze_zero p0 ple u.small
  have tr := (u.row_limit i (pr i)).pow 2
  have tp := pt.const_mul (P i i)
  have hh := le_of_tendsto_of_tendsto tr tp (by
    filter_upwards [(u.covers i).eventually (lt_mem_nhds zero_lt_one)] with n hn
    apply (u.w n).cauchy ps pp i
    by_contra hi
    exact (ne_of_gt hn) ((u.w n).outside i hi))
  rw [mul_zero] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

end Exhaustion

/-- The matrices are integrals over [0,t] of the susceptibility of the
cell probes in the direction of a fixed difference of sources. -/
structure Segment (ι : Type*) where
  read : ι → ℝ → ℝ
  analytic : ∀ i, AnalyticOnNhd ℝ (read i) Set.univ
  H : ℝ → ι → ι → ℝ
  symm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, H t i j = H t j i
  rows : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, Summable (H t i)
  response : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, ∑' j, H t i j = read i t - read i 0
  pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, Pos (H t)
  rest : ∀ t ∈ Set.Icc (0 : ℝ) 1, Pos fun i j => H 1 i j - H t i j

/-- Endpoint agreement propagates along every real multiple of the change. -/
theorem Segment.constant (s : Segment ι) {K : ι → ι → ℝ} (u : Exhaustion ι K)
    (hk : ∀ i j, |s.H 1 i j| ≤ K i j) (he : ∀ i, s.read i 1 = s.read i 0) :
    ∀ i a, s.read i a = s.read i 0 := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hz (i : ι) : ∑' j, s.H 1 i j = 0 := by rw [s.response 1 h1 i, he, sub_self]
  intro i
  have heq : s.read i =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => s.read i 0 := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)]
      with t ht
    have h := u.part_vanishes (s.rows _ h1) (s.symm _ h1) hz hk
      (s.rows t ht) (s.symm t ht) (s.pos t ht) (s.rest t ht) i
    rwa [s.response t ht, sub_eq_zero] at h
  exact congrFun ((s.analytic i).eq_of_eventuallyEq (fun _ _ => analyticAt_const) heq)

end Quench.Identification
