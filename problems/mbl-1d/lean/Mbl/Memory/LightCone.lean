module

public import Mbl.Memory.Protection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic light cones for commuting interactions

For two initially commuting observables, the time-dependent commutator
is controlled by the terms that act on both observables. An exponential
moment for those terms gives a logarithmic light cone. Approximation of
the observables by strictly localized ones has a separate, time-independent
cost. No dimension factor appears.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open NormedSpace

variable {A L : Type*} [CStarAlgebra A] [Fintype L]
    {Φ : L → A} {X Y X₀ Y₀ : A}

omit [Fintype L] in
theorem selfAdjoint_finite_sum (hs : ∀ i, IsSelfAdjoint (Φ i)) (s : Finset L) :
    IsSelfAdjoint (∑ i ∈ s, Φ i) := by
  change star _ = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => (hs i).star_eq

/-- Removing the interactions that can touch both observables leaves
two commuting pieces, each of which fixes one observable. -/
theorem commuting_terms_bound (hs : ∀ i, IsSelfAdjoint (Φ i))
    (hc : ∀ i j, Commute (Φ i) (Φ j)) (hxy : Commute X Y)
    (E : Finset L) (he : ∀ i ∉ E, Commute (Φ i) X ∨ Commute (Φ i) Y) (t : ℝ) :
    ‖orbit (∑ i, Φ i) X t * Y - Y * orbit (∑ i, Φ i) X t‖ ≤
      4 * |t| * (∑ i ∈ E, ‖Φ i‖) * ‖X‖ * ‖Y‖ := by
  classical
  let s := Finset.univ \ E
  let k := s.filter (fun i => Commute (Φ i) Y)
  let b := s.filter (fun i => ¬ Commute (Φ i) Y)
  have hky : Commute (∑ i ∈ k, Φ i) Y :=
    Commute.sum_left _ _ _ fun i hi => (Finset.mem_filter.mp hi).2
  have hbx : Commute (∑ i ∈ b, Φ i) X := by
    refine Commute.sum_left _ _ _ fun i hi => ?_
    obtain ⟨him, hin⟩ := Finset.mem_filter.mp hi
    exact (he i (Finset.mem_sdiff.mp him).2).resolve_right hin
  have hkb : Commute (∑ i ∈ k, Φ i) (∑ i ∈ b, Φ i) :=
    Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => hc i j
  have heq : (∑ i, Φ i) - ((∑ i ∈ k, Φ i) + ∑ i ∈ b, Φ i) = ∑ i ∈ E, Φ i := by
    rw [show (∑ i ∈ k, Φ i) + ∑ i ∈ b, Φ i = ∑ i ∈ s, Φ i from
      Finset.sum_filter_add_sum_filter_not s (fun i => Commute (Φ i) Y) Φ,
      show (∑ i ∈ s, Φ i) = _ from Finset.sum_sdiff_eq_sub (Finset.subset_univ E),
      sub_sub_cancel]
  have h := perturbed_split (selfAdjoint_finite_sum hs Finset.univ) (selfAdjoint_finite_sum hs k)
    (selfAdjoint_finite_sum hs b) hkb hky hbx t
  rw [heq, hxy.eq, sub_self, norm_zero, zero_add] at h
  exact h.trans (by gcongr; exact norm_sum_le _ _)

omit [Fintype L] in
theorem exponential_tail (s : Finset L) (r : L → ℝ) {μ C : ℝ} (hμ : 0 ≤ μ)
    (hs : ∑ i ∈ s, Real.exp (μ * r i) * ‖Φ i‖ ≤ C) (d : ℝ) :
    ∑ i ∈ s with d ≤ r i, ‖Φ i‖ ≤ C * Real.exp (-(μ * d)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), Finset.sum_mul]
  refine (Finset.sum_le_sum (g := fun i => Real.exp (μ * r i) * ‖Φ i‖) ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => by positivity)).trans hs)
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 hμ)) (norm_nonneg _)

variable {s : Finset L} {r : L → ℝ} {μ C d : ℝ}

/-- Here `s` includes the interactions touching the first observable.
Each `r i` bounds the interaction diameter. Only interactions of diameter
at least `d` can also touch the second observable. -/
theorem exponential_commutator (hs : ∀ i, IsSelfAdjoint (Φ i))
    (hc : ∀ i j, Commute (Φ i) (Φ j)) (hxy : Commute X Y)
    (hx : ∀ i ∉ s, Commute (Φ i) X) (hy : ∀ i ∈ s, r i < d → Commute (Φ i) Y)
    (hμ : 0 ≤ μ) (hdec : ∑ i ∈ s, Real.exp (μ * r i) * ‖Φ i‖ ≤ C) (t : ℝ) :
    ‖orbit (∑ i, Φ i) X t * Y - Y * orbit (∑ i, Φ i) X t‖ ≤
      4 * |t| * (C * Real.exp (-(μ * d))) * ‖X‖ * ‖Y‖ := by
  refine (commuting_terms_bound hs hc hxy (s.filter fun i => d ≤ r i) ?_ t).trans ?_
  · intro i hi
    by_cases hm : i ∈ s
    · exact Or.inr (hy i hm (lt_of_not_ge fun hd => hi (Finset.mem_filter.mpr ⟨hm, hd⟩)))
    · exact Or.inl (hx i hm)
  · gcongr
    exact exponential_tail s r hμ hdec d

/-- Beyond distance `(log (1 + |t|) + u) / μ`, the commutator of
initially commuting observables costs at most an `exp (-u)` factor. -/
theorem log_light_cone (hs : ∀ i, IsSelfAdjoint (Φ i))
    (hc : ∀ i j, Commute (Φ i) (Φ j)) (hxy : Commute X Y)
    (hx : ∀ i ∉ s, Commute (Φ i) X) (hy : ∀ i ∈ s, r i < d → Commute (Φ i) Y)
    (hμ : 0 < μ) (hdec : ∑ i ∈ s, Real.exp (μ * r i) * ‖Φ i‖ ≤ C) (t u : ℝ)
    (hd : (Real.log (1 + |t|) + u) / μ ≤ d) :
    ‖orbit (∑ i, Φ i) X t * Y - Y * orbit (∑ i, Φ i) X t‖ ≤
      4 * C * Real.exp (-u) * ‖X‖ * ‖Y‖ := by
  have hC : 0 ≤ C := (Finset.sum_nonneg fun i _ => by positivity).trans hdec
  have ht : |t| * Real.exp (-(μ * d)) ≤ Real.exp (-u) := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have hl := (div_le_iff₀ hμ).mp hd
    exact (show |t| ≤ 1 + |t| by linarith).trans
      ((Real.log_le_iff_le_exp (by positivity : 0 < 1 + |t|)).mp (by linarith))
  refine (exponential_commutator hs hc hxy hx hy hμ.le hdec t).trans ?_
  rw [show 4 * |t| * (C * Real.exp (-(μ * d))) =
    4 * C * (|t| * Real.exp (-(μ * d))) by ring]
  gcongr

/-- A logarithmic light cone for observables admitting localized
approximations. A single choice of radii works whenever the localization
radii and the separation remaining between the supports are at least
`d`. This yields the customary factor of three in the physical distance
by taking `d` to be one third of the distance between the centers. -/
theorem quasilocal_log_light_cone (hs : ∀ i, IsSelfAdjoint (Φ i))
    (hc : ∀ i j, Commute (Φ i) (Φ j)) (hxy : Commute X₀ Y₀)
    (hx : ∀ i ∉ s, Commute (Φ i) X₀) (hy : ∀ i ∈ s, r i < d → Commute (Φ i) Y₀)
    (hμ : 0 < μ) (hdec : ∑ i ∈ s, Real.exp (μ * r i) * ‖Φ i‖ ≤ C)
    {D E : ℝ} (hdx : ‖X - X₀‖ ≤ D * Real.exp (-(μ * d)))
    (hdy : ‖Y - Y₀‖ ≤ E * Real.exp (-(μ * d)))
    (hx₀ : ‖X₀‖ ≤ 1) (hy₀ : ‖Y₀‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (t u : ℝ)
    (hd : (Real.log (1 + |t|) + u) / μ ≤ d) :
    ‖orbit (∑ i, Φ i) X t * Y - Y * orbit (∑ i, Φ i) X t‖ ≤
      (4 * C + 2 * D + 2 * E) * Real.exp (-u) := by
  have hC : 0 ≤ C := (Finset.sum_nonneg fun i _ => by positivity).trans hdec
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hdx) (Real.exp_pos _)
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hdy) (Real.exp_pos _)
  have he : Real.exp (-(μ * d)) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by
      have hl := (div_le_iff₀ hμ).mp hd
      linarith [Real.log_nonneg (show 1 ≤ 1 + |t| by simp)])
  have h1 := hdx.trans (mul_le_mul_of_nonneg_left he hD)
  have h2 := hdy.trans (mul_le_mul_of_nonneg_left he hE)
  refine (approx_commutator (selfAdjoint_finite_sum hs Finset.univ) X Y X₀ Y₀ t).trans ?_
  refine (add_le_add (add_le_add (log_light_cone hs hc hxy hx hy hμ hdec t u hd)
    (le_refl _)) (le_refl _)).trans ?_
  calc
    _ ≤ 4 * C * Real.exp (-u) * 1 * 1 +
        2 * (D * Real.exp (-u)) * 1 + 2 * 1 * (E * Real.exp (-u)) := by gcongr
    _ = _ := by ring

end Mbl.Memory
