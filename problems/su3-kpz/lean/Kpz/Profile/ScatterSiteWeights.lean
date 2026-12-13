import Kpz.Profile.ScatterSiteAction
import Kpz.Profile.ScatterHighestSpace

/-!
# Reading the content from the last nonzero component

When a defining site is added, take the last nonzero component of
a highest vector in the ordered color basis. This component is itself
highest on the register. The contraction with the site acts on that
component by its weight minus the number of earlier colors.
-/

noncomputable section

open Matrix Finset

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)} {b : Fin d → ℂ}
  {v : ι × Fin d → ℂ} {p : Fin d}

def removedWeight (b : Fin d → ℂ) (p i : Fin d) := b i - if p = i then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
lemma final_component (hv : v ≠ 0) :
    ∃ p : Fin d, siteComponent p v ≠ 0 ∧ ∀ j : Fin d, p < j → siteComponent j v = 0 := by
  classical
  let s := Finset.univ.filter (fun i : Fin d => siteComponent i v ≠ 0)
  have hn : s.Nonempty := by
    by_contra h
    apply hv
    funext x
    have h₀ : siteComponent x.2 v = 0 := by
      by_contra h₁
      exact h ⟨x.2, mem_filter.mpr ⟨mem_univ _,h₁⟩⟩
    exact congrFun h₀ x.1
  refine ⟨s.max' hn, (mem_filter.mp (s.max'_mem hn)).2, fun j hj => ?_⟩
  by_contra h
  exact hj.not_ge (Finset.le_max' s j (mem_filter.mpr ⟨mem_univ _, h⟩))

lemma Extremal.component (h : Extremal (totalAction X) v b)
    (hp : ∀ j : Fin d, p < j → siteComponent j v = 0) :
    Extremal X (siteComponent p v) (removedWeight b p) := by
  constructor
  · intro i
    have he := congrArg (siteComponent p) (h.diag i)
    rw [component_action, map_smul] at he
    by_cases hi : p = i
    · rw [ite_eq_left hi] at he
      rw [removedWeight, ite_eq_left hi, sub_smul, one_smul, eq_sub_iff_add_eq]
      simpa only [hi] using he
    rw [ite_eq_right hi, add_zero] at he
    rw [removedWeight, ite_eq_right hi, sub_zero]
    exact he
  intro i j hij
  have he := congrArg (siteComponent p) (h.kill i j hij)
  rw [component_action, map_zero] at he
  by_cases hj : p = j
  · subst j
    rwa [ite_eq_left rfl, hp _ hij, add_zero] at he
  rwa [ite_eq_right hj, add_zero] at he

lemma Extremal.content (h : Extremal (totalAction X) v b)
    (hp : ∀ j : Fin d, p < j → siteComponent j v = 0) :
    siteComponent p (flatten X *ᵥ v) =
      (removedWeight b p p - p.val) • siteComponent p v := by
  have he (j) : X p j *ᵥ siteComponent j v =
      (if j = p then removedWeight b p p • siteComponent p v else 0) +
      (if j < p then -(siteComponent p v) else 0) := by
    rcases lt_trichotomy j p with hj | hj | hj
    · have h₀ := congrArg (siteComponent j) (h.kill p j hj)
      rw [component_action, ite_eq_left rfl, map_zero, ← eq_neg_iff_add_eq_zero] at h₀
      rw [h₀, ite_eq_right hj.ne, ite_eq_left hj, zero_add]
    · subst j
      simp [(h.component hp).diag]
    rw [hp j hj, mulVec_zero, ite_eq_right hj.ne', ite_eq_right hj.not_gt, add_zero]
  rw [component_flatten]
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ p), ← sum_filter, sum_const,
    show Finset.univ.filter (fun j => j < p) = Finset.Iio p by ext; simp,
    Fin.card_Iio, smul_neg, ← Nat.cast_smul_eq_nsmul ℂ, sub_smul, sub_eq_add_neg]

lemma Extremal.component_dominant (h : Extremal (totalAction X) v b)
    (hx : Brackets X X) (hh : Xᴴ = X) (hv : v ≠ 0) {k : Fin d} (hk : k < p) :
    (removedWeight b p p).re + 1 ≤ (removedWeight b p k).re := by
  have h₀ := h.dominant (total_bracket hx) (total_star hh) hv hk
  simp [removedWeight, hk.ne']
  linarith

end Kpz.Profile.Scatter
