module

public import Quench.Rapidities.Joint
public import Quench.Rapidities.Threshold

/-!
# Uniform control near the jumps of a moving staircase
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {ι : Type*} {l : Filter ι} {γ : ℝ} {p : ℝ × ℝ}
  {G X : ι → ℝ} {P : ι → ℝ × ℝ} {U : ι → Fin n → ℝ}

theorem moving_count (hu : Tendsto U l (𝓝 u)) (hx : Tendsto X l (𝓝 x))
    (he : x ∉ Set.range u) :
    ∀ᶠ i in l, count (U i) (X i) = count u x := by
  have ht : ∀ᶠ i in l, ∀ j, U i j ≤ X i ↔ u j ≤ x := by
    refine eventually_all.mpr fun j => ?_
    have hj := tendsto_pi_nhds.mp hu j
    rcases lt_or_gt_of_ne (show u j ≠ x from fun h => he ⟨_,h⟩) with h|h
    · exact (hj.eventually_lt hx h).mono fun _ h' => iff_of_true h'.le h.le
    exact (hx.eventually_lt hj h).mono fun _ h' => iff_of_false h'.not_ge h.not_ge
  exact ht.mono fun _ ht => by simp only [count,ht]

theorem moving_jump (hu : Tendsto U l (𝓝 u)) (ho : StrictMono u)
    {j : Fin n} (hx : Tendsto X l (𝓝 (u j))) :
    ∀ᶠ i in l, count (U i) (X i) =
      if U i j ≤ X i then quantum j + 1/2 else quantum j - 1/2 := by
  have ht : ∀ᶠ i in l, ∀ k, k ≠ j → (U i k ≤ X i ↔ k < j) := by
    refine eventually_all.mpr fun k => ?_
    by_cases he : k = j
    · exact .of_forall fun _ hk => (hk he).elim
    have hk := tendsto_pi_nhds.mp hu k
    rcases lt_or_gt_of_ne he with h|h
    · exact (hk.eventually_lt hx (ho h)).mono fun _ h' _ => iff_of_true h'.le h
    exact (hx.eventually_lt hk (ho h)).mono fun _ h' _ => iff_of_false h'.not_ge h.not_gt
  filter_upwards [ht] with i hi
  rw [count,sum_boole]
  by_cases h : U i j ≤ X i
  · have he : ∀ k, U i k ≤ X i ↔ k ≤ j := by
      intro k
      by_cases h' : k = j
      · simp [h',h]
      rw [hi k h',lt_iff_le_and_ne,and_iff_left h']
    rw [ite_eq_left h,show Finset.univ.filter (fun k => U i k ≤ X i) = Finset.Iic j by
      ext; simp [he], Fin.card_Iic,quantum]
    push_cast;ring
  have he : ∀ k, U i k ≤ X i ↔ k < j := by
    intro k
    by_cases h' : k = j
    · simp [h',h]
    exact hi k h'
  rw [ite_eq_right h,show Finset.univ.filter (fun k => U i k ≤ X i) = Finset.Iio j by
    ext; simp [he], Fin.card_Iio,quantum]
  ring

theorem derivative_point {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a b : ℝ) :
    ∃ y ∈ Set.uIcc a b, f b - f a = deriv f y * (b-a) := by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    rw [uIcc_of_le h.le]
    exact ⟨y,Set.Ioo_subset_Icc_self hy,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  · subst b
    exact ⟨a,Set.left_mem_uIcc,by ring⟩
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
  rw [uIcc_of_ge h.le]
  refine ⟨y,Set.Ioo_subset_Icc_self hy,?_⟩
  linarith [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he]

theorem ray_increment (hg : Tendsto G l (𝓝 γ)) (hu : Tendsto U l (𝓝 u))
    {j : Fin n} (hx : Tendsto X l (𝓝 (u j))) (h : γ ∈ Set.Icc 0 (π/2))
    (hr : ∀ᶠ i in l, G i ∈ Set.Icc 0 (π/2)) (hd : 0 < deriv (ray γ u) (u j)) :
    ∀ᶠ i in l, ∃ k : ℝ, 0 < k ∧
      ray (G i) (U i) (X i) - ray (G i) (U i) (U i j) = k * (X i - U i j) := by
  let T (i : ι) (y : ℝ) := y ∈ Set.uIcc (U i j) (X i) ∧
    ray (G i) (U i) (X i) - ray (G i) (U i) (U i j) =
      deriv (ray (G i) (U i)) y * (X i - U i j)
  let Y (i : ι) := Classical.epsilon (T i)
  have ht : ∀ᶠ i in l, T i (Y i) :=
    hr.mono fun i hi => Classical.epsilon_spec
      (derivative_point (ray_diff hi (U i)) (U i j) (X i))
  have hj := tendsto_pi_nhds.mp hu j
  have hl := hj.min hx
  have hh := hj.max hx
  rw [min_self] at hl
  rw [max_self] at hh
  have hy : Tendsto Y l (𝓝 (u j)) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    (ht.mono fun _ hi => hi.1.1) (ht.mono fun _ hi => hi.1.2)
  filter_upwards [ht,(derivative_limit hg hu hy h hr).eventually_const_lt hd] with i hi hi'
  exact ⟨_,hi',hi.2⟩

theorem Good.bound_near_jump (h : Good p u) (hp : p ∈ region) (d : DressAt p.1)
    (ht : Tendsto P l (𝓝 p)) (hu : Tendsto U l (𝓝 u)) {j : Fin n}
    (hx : Tendsto X l (𝓝 (u j))) (hr : ∀ᶠ i in l, P i ∈ region)
    (he : ∀ᶠ i in l, equations n (P i,U i) = 0) :
    ∀ᶠ i in l, |deviation (U i) (ray (P i).1 (U i)) (P i).2 (X i)| ≤ 1/2 := by
  have hm := ray_increment ht.fst_nhds hu hx hp.1 (hr.mono fun _ hi => hi.1)
    (h.crossing hp d (h.root j))
  have hl := (ray_limit ht.fst_nhds hu hx hp.1).sub
    (ray_limit ht.fst_nhds hu (tendsto_pi_nhds.mp hu j) hp.1)
  rw [sub_self] at hl
  filter_upwards [moving_jump hu h.ordered hx,he,hm,hl.eventually_lt_const zero_lt_one,
    hl.eventually_const_lt neg_one_lt_zero] with i hc hi hm hi₁ hi₂
  obtain ⟨k,hk,he'⟩ := hm
  have hj := equations_zero.mp hi j
  rw [deviation,discrepancy,hc,abs_le]
  split_ifs with hle
  · have h₀ := mul_nonneg hk.le (sub_nonneg.mpr hle)
    constructor <;> linarith
  have h₀ := mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr (le_of_not_ge hle))
  constructor <;> linarith

end Quench.Bethe
end
