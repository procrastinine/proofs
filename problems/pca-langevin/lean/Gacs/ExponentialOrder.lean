import Gacs.ConeWeights
import Gacs.Footprints

/-!
# An exponential support bound for sums in a cone

If a term on a union of supports costs at most `C * exp(g * size)`
times the product of insertion norms, any strictly larger exponent `a`
in a per-spin budget suffices, with an explicit smallness condition.
-/

open Finset Real

noncomputable section

namespace Gacs.LocalWeights

variable {ι X : Type*} [DecidableEq X]

structure Interaction (ι X : Type*) [DecidableEq X] where
  sites : ι → Finset X
  d : ι → ℝ
  C : ℝ
  g : ℝ
  a : ℝ
  ε : ℝ
  acts : ∀ i, (sites i).Nonempty
  size : ∀ i, 0 ≤ d i
  prefactor : 1 ≤ C
  exponent : 0 ≤ g
  weak : C * ε ≤ 1 / 2
  slack : 4 * (C * ε) ≤ a - g
  bound : ∀ x : X, ∀ L : Finset ι,
    (∑ i ∈ L, if x ∈ sites i then d i * exp (a * (sites i).card) else 0) ≤ ε

namespace Interaction

variable (H : Interaction ι X)

theorem C_nonneg : 0 ≤ H.C := le_trans zero_le_one H.prefactor

def P : Footprints ι X where
  F := H.sites
  b i := H.C * H.d i * exp (H.g * (H.sites i).card)
  nonempty := H.acts
  δ := H.C * H.ε
  factor := exp (H.a - H.g)
  nonneg i := mul_nonneg (mul_nonneg H.C_nonneg (H.size i)) (exp_pos _).le
  small := H.weak
  growth := exp_le_exp.mpr H.slack
  budget x L := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (H.bound x L) H.C_nonneg)
    rw [mul_sum]
    apply le_of_eq
    refine sum_congr rfl ?_
    intro i _
    split
    · rw [← exp_nat_mul, mul_assoc, ← exp_add, ← mul_assoc H.C (H.d i)]
      congr 2
      ring
    · rw [mul_zero]

def fee (A : Finset ι) :=
  (if A.Nonempty then H.C else 1) * (∏ i ∈ A, H.d i) * exp (H.g * (A.biUnion H.sites).card)

theorem fee_le (A : Finset ι) : H.fee A ≤ ∏ i ∈ A, H.P.b i := by
  have ha : (if A.Nonempty then H.C else 1) ≤ H.C ^ A.card := by
    split
    · rename_i h
      exact le_self_pow₀ H.prefactor (card_pos.mpr h).ne'
    · exact one_le_pow₀ H.prefactor
  have hb : ((A.biUnion H.sites).card : ℝ) ≤ ∑ i ∈ A, ((H.sites i).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := A) (t := H.sites))
  have hc : exp (H.g * (A.biUnion H.sites).card) ≤
      ∏ i ∈ A, exp (H.g * (H.sites i).card) := by
    rw [← exp_sum, ← mul_sum]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb H.exponent)
  have hd : 0 ≤ ∏ i ∈ A, H.d i := prod_nonneg (fun i _ => H.size i)
  simp only [fee, P, prod_mul_distrib, prod_const]
  exact mul_le_mul (mul_le_mul_of_nonneg_right ha hd) hc (exp_pos _).le
    (mul_nonneg (pow_nonneg H.C_nonneg _) hd)

variable [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
  {C : PointedCone ℝ V}

/-- For each forced set `A`, `keep` replaces its part by a reference
factor, and `put` replaces it by the possibly signed term on this set.
The order bound is required on that part alone. -/
theorem sum_mem (w : Finset ι → V) (keep put : Finset ι → V →ₗ[ℝ] V)
    (base : w ∅ ∈ C) (positive : ∀ A v, v ∈ C → keep A v ∈ C)
    (localBound : ∀ A v, v ∈ C → OrderBound C (put A v) (H.fee A • keep A v))
    (separate : ∀ A B, Disjoint A B →
      (∀ i ∈ A, ∀ j ∈ B, Disjoint (H.sites i) (H.sites j)) →
      keep A (w B) = w B ∧ put A (w B) = w (A ∪ B))
    (L : Finset ι) : (∑ A ∈ L.powerset, w A) ∈ C := by
  have hs (A B : Finset ι) (hd : Disjoint A B)
      (ht : ∀ i ∈ A, ∀ j ∈ B, ¬ H.P.control.touch i j) :=
    separate A B hd fun i hi j hj =>
      disjoint_left.mpr fun x hx hy => ht i hi j hj ⟨x,hx,hy⟩
  let h : H.P.control.LocalOrder C w := {
    base := base
    keep := keep
    put := put
    bound := fun A v hv => (localBound A v hv).weaken (scale_le (positive A v hv) (H.fee_le A))
    keep_eq := fun A B hd ht => (hs A B hd ht).1
    put_eq := fun A B hd ht => (hs A B hd ht).2
  }
  exact Control.cone_sum h L

end Interaction
end Gacs.LocalWeights
