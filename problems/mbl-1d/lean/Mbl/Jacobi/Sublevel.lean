module

public import Mbl.Probability.Disorder
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Packing points of a polynomial sublevel set on the real line

Two points farther apart than the total length of the sublevel set have
a threshold crossing strictly between them. Assigning one crossing to
each gap between consecutive sampled points gives a bound by the degree.
The argument also applies when an energy is chosen separately for each
field value, without any continuity of the choice.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory Polynomial
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

/-- The length of the sublevel set in a bounded spectral window. -/
def sublevelLength (p : ℝ[X]) (M δ : ℝ) :=
  volume.real {z : ℝ | z ∈ Set.Icc (-M) M ∧ |p.eval z| ≤ δ}

lemma sublevelLength_nonneg (p : ℝ[X]) (M δ : ℝ) : 0 ≤ sublevelLength p M δ :=
  ENNReal.toReal_nonneg

variable {p : ℝ[X]} {M δ x y : ℝ}

private lemma between (hx : x ∈ Set.Icc (-M) M) (hy : y ∈ Set.Icc (-M) M)
    (hp : |p.eval x| < δ) (hxy : x < y) (hd : sublevelLength p M δ < y - x) :
    ∃ z, |p.eval z| = δ ∧ x < z ∧ z < y := by
  let E := {t : ℝ | t ∈ Set.Icc (-M) M ∧ |p.eval t| ≤ δ}
  have hl : volume E ≠ ∞ :=
    measure_ne_top_of_subset (fun _ (h : _ ∈ E) => h.1) measure_Icc_lt_top.ne
  have hnot : ¬ Set.Icc x y ⊆ E := by
    intro h
    apply hd.not_ge
    rw [← Real.volume_real_Icc_of_le hxy.le]
    exact ENNReal.toReal_mono hl (measure_mono h)
  obtain ⟨u, hu, he⟩ := Set.not_subset.mp hnot
  have hh : δ < |p.eval u| := lt_of_not_ge fun h =>
    he ⟨⟨hx.1.trans hu.1, hu.2.trans hy.2⟩, h⟩
  obtain ⟨z, hz, hze⟩ := intermediate_value_Ioo hu.1
    (continuous_abs.comp p.continuous).continuousOn (show δ ∈ Set.Ioo |p.eval x| |p.eval u| from ⟨hp, hh⟩)
  exact ⟨z, hze, hz.1, hz.2.trans_le hu.2⟩

/-- Count by the roots of the squared polynomial minus δ squared. -/
theorem crossing_card {J : Type*} [Fintype J] (e : J → ℝ)
    (hinj : Function.Injective e) (hp : ∀ i, |p.eval (e i)| < δ)
    (hcross : ∀ i j, e i < e j → ∃ z, |p.eval z| = δ ∧ e i < z ∧ z < e j) :
    Fintype.card J ≤ 2 * p.natDegree + 1 := by
  classical
  rcases isEmpty_or_nonempty J with h | h
  · simp
  obtain ⟨m, hm, hmax⟩ := exists_max_image univ e univ_nonempty
  let q := p ^ 2 - C (δ ^ 2)
  have hq (z : ℝ) : q.eval z = |p.eval z| ^ 2 - δ ^ 2 := by
    simp [q, sq_abs]
  have hn : q ≠ 0 := by
    intro hz
    have h := hq (e m)
    rw [hz, eval_zero] at h
    exact (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hp m).le)).mpr
      (hp m) |>.ne (by linarith)
  let s := univ.erase m
  have hr (i) (hi : i ∈ s) : ∃ z : ℝ,
      |p.eval z| = δ ∧ e i < z ∧ ∀ k, e i < e k → z < e k := by
    have hlt := (hmax i (mem_univ i)).lt_of_ne (hinj.ne (mem_erase.mp hi).1)
    let t := univ.filter fun j => e i < e j
    obtain ⟨j, hj, hmin⟩ := exists_min_image t e ⟨m, mem_filter.mpr ⟨hm, hlt⟩⟩
    have hij := (mem_filter.mp hj).2
    obtain ⟨z, hz, hi', hj'⟩ := hcross i j hij
    exact ⟨z, hz, hi', fun k hk => hj'.trans_le (hmin k (mem_filter.mpr ⟨mem_univ k, hk⟩))⟩
  choose! z hz using hr
  have hcard : s.card ≤ q.roots.toFinset.card := by
    apply card_le_card_of_injOn z
    · intro i hi
      apply Multiset.mem_toFinset.mpr
      rw [mem_roots hn, IsRoot.def, hq, (hz i hi).1, sub_self]
    · intro i hi j hj hze
      rcases lt_trichotomy (e i) (e j) with h | h | h
      · exact ((hz i hi).2.2 j h).not_ge (hze.symm ▸ (hz j hj).2.1.le) |>.elim
      · exact hinj h
      · exact ((hz j hj).2.2 i h).not_ge (hze ▸ (hz i hi).2.1.le) |>.elim
  have hdg : q.natDegree ≤ 2 * p.natDegree :=
    (natDegree_sub_le _ _).trans (by simp [natDegree_pow])
  have hs := hcard.trans (q.roots.toFinset_card_le.trans (q.card_roots'.trans hdg))
  rw [← card_univ, ← card_erase_add_one hm]
  exact Nat.add_le_add_right hs _

/-- Points separated by more than the total sublevel length have a
threshold crossing in each gap. -/
theorem sublevel_card {J : Type*} [Fintype J] (e : J → ℝ)
    (he : ∀ i, e i ∈ Set.Icc (-M) M) (hp : ∀ i, |p.eval (e i)| < δ)
    (hd : ∀ i j, i ≠ j → sublevelLength p M δ < |e i - e j|) :
    Fintype.card J ≤ 2 * p.natDegree + 1 := by
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra hne
    have h := hd i j hne
    rw [hij, sub_self, abs_zero] at h
    exact h.not_ge (sublevelLength_nonneg _ _ _)
  refine crossing_card e hinj hp fun i j hij => ?_
  have hh := hd j i (hinj.ne_iff.mp hij.ne')
  rw [abs_of_pos (sub_pos.mpr hij)] at hh
  exact between (he _) (he _) (hp i) hij hh

/-- If the parameter changes by at most D times the energy change, a
Hölder interval law charges the total sublevel length up to a degree factor.
A positive slack τ avoids any exceptional zero-length case. -/
theorem sublevel_measure {E : Set ℝ} (e : E → ℝ)
    (he : ∀ x, e x ∈ Set.Icc (-M) M) (hp : ∀ x, |p.eval (e x)| < δ)
    {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hl : ∀ x y : E, |x.val - y.val| ≤ D * |e x - e y|)
    {μ : Measure ℝ} {q : ℝ → ℝ≥0∞} (hμ : IntervalBound μ q) :
    μ E ≤ (2 * p.natDegree + 1 : ℕ) * q (2 * (D * (sublevelLength p M δ + τ))) := by
  have hu := sublevelLength_nonneg p M δ
  have hr : 0 < D * (sublevelLength p M δ + τ) := by positivity
  suffices hh : ∃ t : Finset ℝ, t.card ≤ 2 * p.natDegree + 1 ∧ ↑t ⊆ E ∧
      E ⊆ ⋃ z ∈ t, Set.Icc (z - D * (sublevelLength p M δ + τ))
        (z + D * (sublevelLength p M δ + τ)) by
    obtain ⟨_, ht, _, hc⟩ := hh
    exact hμ.of_cover hr.le ht hc
  apply finite_interval_cover hr
  intro t ht hsep
  let f : t → E := fun x => ⟨x.val, ht x.property⟩
  rw [← Fintype.card_coe]
  refine sublevel_card (fun x => e (f x)) (fun _ => he _) (fun _ => hp _) ?_
  intro i j hij
  have h := hsep i.property j.property (fun heq => hij (Subtype.ext heq))
  exact (lt_add_of_pos_right _ hτ).trans_le (le_of_mul_le_mul_left
    (h.trans (hl (f i) (f j))) hD)

end Mbl.Jacobi
