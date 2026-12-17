import Kpz.ThermalCurrent.VertexTerm

/-!
# The one-step inequality for all projected differences

Only the term with no newly marked site and no removal requires
a separate contraction estimate. All other terms are controlled
by the local rules.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

variable {D M : ℝ}


variable [NeZero d] [Nonempty α] {Q : Fin N → Obs d n}
   {g r θ μ : ℝ} {F B P L : Finset (Fin n)} {m : ℕ}

omit [NeZero d] [Nonempty α] in
theorem diff_nonnegative (hθ : 0 ≤ θ) (hμ : 0 ≤ μ) (R : Gate α d)
    (Q : Fin N → Obs d n) (B S U : Finset (Fin n)) (k : ℕ) :
    0 ≤ diffStep θ μ (envelope R Q B) S U k := by
  refine add_nonneg (mul_nonneg hθ (envelope_nonneg ..)) ?_
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg hμ _) (envelope_nonneg ..)

omit [NeZero d] [Nonempty α] in
theorem step_sum (S U : Finset (Fin n)) (x y : ℝ)
    (f : Finset (Fin n) → Finset (Fin n) → ℝ)
    (h : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hz : h ∅ ∅ ≤ x*y) (hh : ∀ A ∈ S.powerset, ∀ L ∈ (U \ A).powerset, h A L ≤ f A L) :
    ∑ A ∈ S.powerset, ∑ L ∈ (U \ A).powerset, h A L ≤
      x*y + ∑ A ∈ S.powerset, ∑ L ∈ (U \ A).powerset,
        if A = ∅ ∧ L = ∅ then 0 else f A L := by
  have he : x*y = ∑ A ∈ S.powerset, ∑ L ∈ (U \ A).powerset,
      if A = ∅ then if L = ∅ then x*y else 0 else 0 := by
    simp
  conv_rhs => lhs; rw [he]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun A hA => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun L hL => ?_
  by_cases h₁ : A = ∅
  · by_cases h₂ : L = ∅
    · subst A L; simpa using hz
    · simpa only [h₁,h₂,ite_false,ite_true,and_false,zero_add] using hh A hA L hL
  · simpa only [h₁,ite_false,false_and,zero_add] using hh A hA L hL

theorem LocalRules.step (hr : LocalRules R g r)
    (hx : ∀ a, OnSites (B ∪ P) (Q a))
    (hp : ∀ i ∈ P, ∀ j ∈ S, i < j) (hb : Disjoint (B ∪ P) S)
    (hsize : (B ∪ S).card ≤ m) (hμ : r * (m*g) ≤ μ)
    (hu : U ⊆ S) (k : ℕ) (hθ : 0 ≤ θ)
    (hdiag : ∀ a, ‖sweep R ((B ∪ P) ∪ (S \ U))
      (traceSites U (mixed (B ∪ P) S (power R (Q a) k)))‖ ≤
        θ * envelope R Q (B ∪ P) S U k) :
    envelope R Q (B ∪ P) S U (k+1) ≤ diffStep θ μ (envelope R Q (B ∪ P)) S U k := by
  have hm : 0 ≤ μ := (mul_nonneg hr.rate (mul_nonneg (Nat.cast_nonneg _) hr.radius)).trans hμ
  apply (pi_norm_le_iff_of_nonneg (diff_nonnegative hθ hm _ _ _ _ _ _)).mpr
  intro a
  rw [recurrence hb hu]
  refine (norm_sum_le_of_le _ fun _ _ => norm_sum_le _ _).trans ?_
  unfold diffStep
  refine step_sum _ _ _ _ _ (fun F L => ‖term R (Q a) (B ∪ P) S U F L k‖) ?_ ?_
  · rw [term_zero]
    exact hdiag a
  · exact fun F hF L hL => hr.term_bound hx hp hb hsize hμ hu
      (mem_powerset.mp hF) (mem_powerset.mp hL) k a

end Sparse
end Kpz.ThermalCurrent
