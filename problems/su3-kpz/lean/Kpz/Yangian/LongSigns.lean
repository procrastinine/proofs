import Kpz.Yangian.LongTerms

/-!
# Choosing the direction of the Cartan weight

Let a and b be long roots adding to the highest root. Weight
a lowering pair (j,k) by the pairing of j with a−b. Positive
weight forces b−j and a−k to have squared length greater than
two provided j and k have squared length at least one. This
is sufficient to kill the two crossed commutators.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.ThermalCurrent
namespace Kpz.Yangian.RootBasis.LongSplit

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {ρ ν w : I → ℝ}
    {θ a b j k : J} {v : One d}
    {x : Matrix (Fin d) Unit ℂ}

lemma orthogonal (fr : RootFrame R ρ) {i l : J}
    (hh : 2 < (R.rootWeight i - R.rootWeight l) ⬝ᵥ (R.rootWeight i - R.rootWeight l)) :
    adM (R.E i) (R.F l) = 0 := by
  have hn : i ≠ l := by
    rintro rfl
    rw [sub_self,zero_dotProduct] at hh
    norm_num at hh
  rw [ad_skew, RootBrackets.F, R.mixed l i hn.symm, neg_eq_zero]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hl : R.N l p i = 0 := by
    by_contra h
    rw [weight_add h,add_sub_cancel_left] at hh
    exact (fr.short p).not_gt hh
  have hi : R.N i p l = 0 := by
    by_contra h
    rw [weight_add h,sub_add_cancel_left,neg_dotProduct,dotProduct_neg,neg_neg] at hh
    exact (fr.short p).not_gt hh
  rw [hi,hl,Complex.ofReal_zero,zero_smul,zero_smul,add_zero]

variable (R θ a b)

/-- A splitting of the highest root into two long roots. -/
structure Pair : Prop where
  grading : R.Grading θ (R.values (R.rootWeight θ))
  longA : R.rootWeight a ⬝ᵥ R.rootWeight a = 2
  longB : R.rootWeight b ⬝ᵥ R.rootWeight b = 2
  bracket : R.N a b θ ≠ 0
  length : ∀ i, 1 ≤ R.rootWeight i ⬝ᵥ R.rootWeight i

variable {R θ a b}
namespace Pair

variable (P : Pair R θ a b)
include P

lemma pairing : R.rootWeight a ⬝ᵥ R.rootWeight b = -1 := by
  have hg : R.rootWeight θ ⬝ᵥ R.rootWeight b = 1 := (P.grading.split P.bracket).2
  rw [weight_add P.bracket,add_dotProduct,P.longB] at hg
  linarith

lemma positive : 0 < R.values (R.rootWeight a - R.rootWeight b) a := by
  change 0 < (R.rootWeight a - R.rootWeight b) ⬝ᵥ R.rootWeight a
  rw [sub_dotProduct,dotProduct_comm (R.rootWeight b),P.pairing,P.longA]
  norm_num

lemma zero : R.values (R.rootWeight a - R.rootWeight b) θ = 0 := by
  change (R.rootWeight a - R.rootWeight b) ⬝ᵥ R.rootWeight θ = 0
  rw [weight_add P.bracket,sub_dotProduct,dotProduct_add,dotProduct_add,P.longA,P.longB,
    dotProduct_comm (R.rootWeight b) (R.rootWeight a)]
  ring

lemma crosses (fr : RootFrame R ρ) (hj : R.N j k θ ≠ 0)
    (hc : 0 < R.values (R.rootWeight a - R.rootWeight b) j) :
    adM (R.E b) (R.F j) = 0 ∧ adM (R.E a) (R.F k) = 0 := by
  have hg : R.rootWeight θ ⬝ᵥ R.rootWeight j = 1 := (P.grading.split hj).1
  rw [weight_add P.bracket,add_dotProduct] at hg
  change 0 < (R.rootWeight a - R.rootWeight b) ⬝ᵥ R.rootWeight j at hc
  rw [sub_dotProduct] at hc
  have h : 2 < (R.rootWeight b - R.rootWeight j) ⬝ᵥ (R.rootWeight b - R.rootWeight j) := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,P.longB,
      dotProduct_comm (R.rootWeight j) (R.rootWeight b)]
    linarith [P.length j]
  refine ⟨orthogonal fr h,orthogonal fr ?_⟩
  have he : R.rootWeight a - R.rootWeight k = -(R.rootWeight b - R.rootWeight j) := by
    have h' := (weight_add P.bracket).symm.trans (weight_add hj)
    linear_combination (norm := abel) h'
  rwa [he,neg_dotProduct,dotProduct_neg,neg_neg]

lemma term (fr : RootFrame R ρ) (hx : R.HighestColumn ν x)
    (hl : R.values ν a = R.values ν b) (hp : 0 < R.values ν a)
    (j k : J) :
    ∃ r : ℝ, 0 ≤ r ∧ (a = j → b = k → 0 < r) ∧
      ((R.values (R.rootWeight a - R.rootWeight b) j:ℂ) * R.N j k θ) •
        (projection R a b * (R.F j * (R.F k * (x*xᴴ)))) =
        ((R.N a b θ:ℂ) * r) • (x*xᴴ) := by
  by_cases hj : R.N j k θ = 0
  · refine ⟨0,le_rfl,fun ea eb => (P.bracket (by rwa [ea,eb])).elim,?_⟩
    simp [hj]
  rcases lt_trichotomy 0 (R.values (R.rootWeight a - R.rootWeight b) j) with hc | hc | hc
  · obtain ⟨u,t⟩ := P.crosses fr hj hc
    obtain ⟨r,hr,hr',he⟩ := weighted fr P.grading P.bracket hj u t hx hl hp hc
    exact ⟨r,hr,fun ea _ => hr' ea,he⟩
  · refine ⟨0,le_rfl,fun e _ => (P.positive.ne (by subst j; exact hc)).elim,?_⟩
    simp [← hc]
  have hk : R.values (R.rootWeight a - R.rootWeight b) k =
      -R.values (R.rootWeight a - R.rootWeight b) j := by
    have h₀ := R.values_add (R.rootWeight a - R.rootWeight b) j k θ hj
    linarith [P.zero]
  have hk' := (neg_pos.mpr hc).trans_eq hk.symm
  obtain ⟨u,t⟩ := P.crosses fr (reversed hj) hk'
  obtain ⟨r,hr,_,he⟩ := weighted fr P.grading P.bracket (reversed hj) u t hx hl hp hk'
  refine ⟨r,hr,fun e _ => (P.positive.not_gt (by subst j; exact hc)).elim,?_⟩
  rw [hk,R.anti k j,Complex.ofReal_neg,Complex.ofReal_neg,neg_mul_neg,
    swap fr P.bracket hx hl (reversed hj)] at he
  exact he

/-- Nonvanishing of the projected split sum contradicts preservation
of the line through the single lowering of the highest root. -/
theorem obstructs (fr : RootFrame R ρ) (hx : R.HighestColumn ν x)
    (hl : R.values ν a = R.values ν b) (hp : 0 < R.values ν a) :
    ¬ R.Commuting := by
  classical
  intro H
  choose r hr hr' he using P.term fr hx hl hp
  have hs : 0 < ∑ j, ∑ k, r j k :=
    Finset.sum_pos' (fun j _ => Finset.sum_nonneg (fun k _ => hr j k))
      ⟨a,mem_univ _,Finset.sum_pos' (fun k _ => hr a k) ⟨b,mem_univ _,hr' a b rfl rfl⟩⟩
  let u := R.rootWeight a - R.rootWeight b
  have : Nonempty J := ⟨θ⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (hx.outer.eigenline P.grading fr.positive.ne' (H _ u))
  have hP := congrArg (fun Z => projection R a b * Z) hc
  rw [hx.outer.splitting (diagonal fr hx θ),mul_sub,mul_smul_comm,mul_smul_comm,
    kills fr P.bracket hx hl,smul_zero,smul_zero,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at hP
  unfold u at hP
  simp only [Finset.mul_sum,mul_smul_comm,he] at hP
  simp only [←Finset.sum_smul,←Finset.mul_sum,←Complex.ofReal_sum] at hP
  have hx' : x*xᴴ ≠ 0 := by
    open scoped ComplexOrder in
    exact mt Matrix.self_mul_conjTranspose_eq_zero.mp hx.nonzero
  exact smul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr P.bracket)
    (Complex.ofReal_ne_zero.mpr hs.ne')) hx' hP

end Pair
end Kpz.Yangian.RootBasis.LongSplit

