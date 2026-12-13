module

public import Quench.Rapidities.Weight

/-!
# The jumps of the centred staircase
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem count_bound (u : Fin n → ℝ) (x : ℝ) : |count u x| ≤ (n:ℝ)/2 := by
  have hl : 0 ≤ ∑ j, if u j ≤ x then (1:ℝ) else 0 :=
    sum_nonneg fun _ _ => by split <;> norm_num
  have hu : ∑ j, (if u j ≤ x then (1:ℝ) else 0) ≤ n := by
    simpa using sum_le_sum (s := Finset.univ)
      (f := fun j => if u j ≤ x then (1:ℝ) else 0)
      (g := fun _ => (1:ℝ)) (fun _ _ => by split <;> norm_num)
  rw [count,abs_le]
  constructor <;> linarith

@[fun_prop] theorem count_measurable (u : Fin n → ℝ) : Measurable (count u) := by
  refine Measurable.sub (measurable_fun_sum _ (fun i _ => ?_)) measurable_const
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem count_regular (hx : x ∉ Set.range u) :
    ∀ᶠ t in 𝓝 x, count u t = count u x := by
  have he : ∀ᶠ t in 𝓝 x, ∀ i, u i ≤ t ↔ u i ≤ x := by
    refine eventually_all.mpr fun i => ?_
    rcases lt_or_gt_of_ne (show u i ≠ x from fun e => hx ⟨_,e⟩) with h|h
    · exact (lt_mem_nhds h).mono fun _ ht => iff_of_true ht.le h.le
    exact (gt_mem_nhds h).mono fun _ ht => iff_of_false ht.not_ge h.not_ge
  exact he.mono fun t ht => by simp only [count,ht]

theorem count_left (hu : StrictMono u) (j : Fin n) :
    ∀ᶠ t in 𝓝[<] (u j), count u t = quantum j - 1/2 := by
  have he : ∀ᶠ t in 𝓝[<] (u j), ∀ i, u i ≤ t ↔ i < j := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i < j
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hu h))] with _ ht
      exact iff_of_true ht.le h
    filter_upwards [self_mem_nhdsWithin] with _ ht
    exact iff_of_false ((mem_Iio.mp ht).trans_le (hu.monotone (le_of_not_gt h))).not_ge h
  filter_upwards [he] with t ht
  rw [count,sum_boole,show Finset.univ.filter (fun i => u i ≤ t) = Finset.Iio j by ext; simp [ht],
    Fin.card_Iio,quantum]
  ring

theorem count_right (hu : StrictMono u) (j : Fin n) :
    ∀ᶠ t in 𝓝[≥] (u j), count u t = quantum j + 1/2 := by
  have he : ∀ᶠ t in 𝓝[≥] (u j), ∀ i, u i ≤ t ↔ i ≤ j := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i ≤ j
    · filter_upwards [self_mem_nhdsWithin] with _ ht
      exact iff_of_true ((hu.monotone h).trans ht) h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hu (lt_of_not_ge h)))] with _ ht
    exact iff_of_false ht.not_ge h
  filter_upwards [he] with t ht
  rw [count,sum_boole,show Finset.univ.filter (fun i => u i ≤ t) = Finset.Iic j by ext; simp [ht],
    Fin.card_Iic,quantum]
  push_cast
  ring

namespace Filled

variable (h : Filled ξ K R u z c)

include h

theorem diff : Differentiable ℝ z := fun x => (h.phase x).differentiableAt

theorem bound_D (hc : |c| ≤ 1/2) (x : ℝ) : ‖discrepancy u z x‖ ≤ 1 := by
  have he := h.bound x
  unfold deviation at he
  rw [Real.norm_eq_abs]
  simpa only [sub_zero] using (abs_sub_le (discrepancy u z x) c 0).trans (show _ ≤ 1 by rw [sub_zero];linarith)

theorem bound_z (hc : |c| ≤ 1/2) (x : ℝ) : ‖z x‖ ≤ 1+(n:ℝ)/2 := by
  rw [Real.norm_eq_abs]
  have h₀ := abs_sub_le (z x) (count u x) 0
  rw [sub_zero,sub_zero] at h₀
  exact h₀.trans (add_le_add (h.bound_D hc _) (count_bound _ _))

theorem measurable_D : Measurable (discrepancy u z) :=
  h.diff.continuous.measurable.sub (count_measurable _)

theorem measurable_d : Measurable (deviation u z c) := h.measurable_D.sub measurable_const

theorem value (j : Fin n) : deviation u z c (u j) = -(1/2) := by
  have he := mem_of_mem_nhdsWithin self_mem_Ici (count_right h.ordered j)
  rw [deviation,discrepancy,h.root,he]
  ring

theorem regular (hx : x ∉ Set.range u) :
    HasDerivAt (deviation u z c) (deriv z x) x := by
  refine (((h.diff x).hasDerivAt.sub_const (count u x)).sub_const c).congr_of_eventuallyEq ?_
  exact (count_regular hx).mono fun t ht => by simp only [deviation,discrepancy,ht]

/-- A primitive with matching endpoint values has no jump, even
when the counting function itself ceases to be monotone. -/
theorem continuous_primitive {P : ℝ → ℝ} (hp : Continuous P) (he : P (1/2) = P (-(1/2))) :
    Continuous (fun x => P (deviation u z c x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ Set.range u
  · obtain ⟨j,rfl⟩ := hx
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have ht := hp.comp (h.diff.continuous.sub (continuous_const (y := quantum j - 1/2))
        |>.sub (continuous_const (y := c)))
      have ht' := ht.continuousWithinAt (x := u j) (s := Iio (u j))
      simp only [ContinuousWithinAt,Function.comp_def,Pi.sub_apply,h.root,
        show quantum j + c - (quantum j - 1/2) - c = 1/2 by ring,he] at ht'
      rw [ContinuousWithinAt,h.value]
      exact ht'.congr' ((count_left h.ordered j).mono fun t h' => by
        simp only [deviation,discrepancy,h'])
    · have ht := hp.comp (h.diff.continuous.sub (continuous_const (y := quantum j + 1/2))
        |>.sub (continuous_const (y := c)))
      have ht' := ht.continuousWithinAt (x := u j) (s := Ioi (u j))
      simp only [ContinuousWithinAt,Function.comp_def,Pi.sub_apply,h.root,
        show quantum j + c - (quantum j + 1/2) - c = -(1/2) by ring] at ht'
      rw [ContinuousWithinAt,h.value]
      exact ht'.congr' (((count_right h.ordered j).filter_mono
        (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).mono fun t h' => by
          simp only [deviation,discrepancy,h'])
  exact hp.continuousAt.comp (h.regular hx).continuousAt

end Filled

end Quench.Bethe
end
