import Kpz.YangianCorrected.FiniteTest

/-!
# The finite test when the cubic part of the corrections vanishes

The relation for a corrected spin charge is a polynomial of degree three in the corrections. Suppose that the sum of the corrections alone gives no cubic term, as happens for
operators that are quadratic in fermions. Two corrections at a time then suffice for the test, and for a pair it is enough to test the terms that contain both of them.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
open Axis Finset
attribute [local instance 100] LieRing.ofAssociativeRing

section Polynomial
variable {A : Type*} [Ring A] (q x : Triple A)

/-- The relation without the part that is cubic in the correction. -/
def truncated (y : Triple A) : A := residual q (x+y)-⁅⁅y e,y f⁆,y h⁆

/-- The terms that contain two different corrections and the ordered spins. -/
def mixed (x y z : Triple A) : A :=
  ⁅⁅y e,z f⁆+⁅z e,y f⁆,x h⁆+⁅⁅x e,y f⁆+⁅y e,x f⁆,z h⁆+⁅⁅x e,z f⁆+⁅z e,x f⁆,y h⁆

theorem truncated_form (y : Triple A) : truncated q x y = residual q x+
    (⁅⁅x e,x f⁆,y h⁆+⁅⁅x e,y f⁆+⁅y e,x f⁆,x h⁆-4*((q f*y e-y f*q e)*q h))+(⁅⁅y e,y f⁆,x h⁆+⁅⁅x e,y f⁆+⁅y e,x f⁆,y h⁆) := by
  simp only [truncated,residual,Pi.add_apply,add_lie,lie_add,add_mul,mul_add,sub_mul,mul_sub]
  abel

theorem truncated_degree : DegreeAtMost 2 (truncated q x) := by
  have e1 := degree_axis (A:=A) e
  have f1 := degree_axis (A:=A) f
  have h1 := degree_axis (A:=A) h
  have c (a : A) : DegreeAtMost 0 fun _ : Triple A => a := .const a
  have l : DegreeAtMost 1 fun y : Triple A => ⁅x e,y f⁆+⁅y e,x f⁆ := ((c (x e)).commutator f1).add (e1.commutator (c (x f)))
  have h₁ : DegreeAtMost 1 fun y : Triple A => ⁅⁅x e,x f⁆,y h⁆+⁅⁅x e,y f⁆+⁅y e,x f⁆,x h⁆-4*((q f*y e-y f*q e)*q h) :=
    (((c ⁅x e,x f⁆).commutator h1).add (l.commutator (c (x h)))).sub ((c 4).mul ((((c (q f)).mul e1).sub (f1.mul (c (q e)))).mul (c (q h))))
  have h₂ : DegreeAtMost 2 fun y : Triple A => ⁅⁅y e,y f⁆,x h⁆+⁅⁅x e,y f⁆+⁅y e,x f⁆,y h⁆ := ((e1.commutator f1).commutator (c (x h))).add (l.commutator h1)
  have h₃ := (((c (residual q x)).succ.add h₁).succ.add h₂)
  rwa [show truncated q x = _ from funext (truncated_form q x)]

theorem truncated_pair (y z : Triple A) : truncated q x (y+z) = truncated q x y+truncated q x z-truncated q x 0+mixed x y z := by
  simp only [truncated_form,mixed,Pi.add_apply,Pi.zero_apply,add_lie,lie_add,lie_zero,zero_lie,add_mul,mul_add,sub_mul,mul_sub,mul_zero,zero_mul]
  abel

end Polynomial

namespace Chain
variable {ι A : Type*} [Ring A] (C : Chain ι A) {s : Finset ι} {m n : ℕ}

/-- The relation holds for all corrections if their sums have no cubic part, if it holds for single corrections and if the terms with two corrections vanish. Only corrections
that cross every interior cut of an interval enter the last two conditions. -/
theorem of_quadratic (hmn : m ≤ n) (hs : C.Inside m n s) (hc : ∀ t ⊆ s, ⁅⁅(∑ i ∈ t, C.term i) e,(∑ i ∈ t, C.term i) f⁆,(∑ i ∈ t, C.term i) h⁆ = 0)
    (h₁ : ∀ a b, m ≤ a → a ≤ b → b ≤ n → ∀ t ⊆ s, C.Inside a b t → t.card ≤ 1 → C.Covers a b t → C.Passes a b t)
    (h₂ : ∀ a b, m ≤ a → a ≤ b → b ≤ n → ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (a ≤ C.lo i ∧ C.hi i ≤ b) → (a ≤ C.lo j ∧ C.hi j ≤ b) →
      (∀ k, a < k → k < b → (C.lo i < k ∧ k < C.hi i) ∨ (C.lo j < k ∧ k < C.hi j)) → mixed (ordered C.site a b) (C.term i) (C.term j) = 0) : C.Passes m n s := by
  classical
  have key (a b : ℕ) (t : Finset ι) (ht : t ⊆ s) : C.Passes a b t ↔ truncated (total C.site a b) (ordered C.site a b) (∑ i ∈ t, C.term i) = 0 := by
    rw [truncated,hc t ht,sub_zero]
    rfl
  suffices h : ∀ d a b, b-a = d → m ≤ a → a ≤ b → b ≤ n → ∀ t ⊆ s, C.Inside a b t → C.Passes a b t from h (n-m) m n rfl le_rfl hmn le_rfl s (by rfl) hs
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b hd hma hab hbn t ht' hit
    -- intervals with an uncrossed cut
    have hcut (u : Finset ι) (hu : u ⊆ t) (hc : ¬C.Covers a b u) : C.Passes a b u := by
      obtain ⟨k,hk,hsplit⟩ := not_subset.mp hc
      obtain ⟨hak,hkb⟩ := mem_Ioo.mp hk
      exact C.of_severed hak.le hkb.le (fun i hi => hit i (hu hi)) hsplit (fun v hv => ih (k-a) (by omega) a k rfl hma hak.le (hkb.le.trans hbn) v (hv.trans (hu.trans ht')))
        fun v hv => ih (b-k) (by omega) k b rfl (hma.trans hak.le) hkb.le hbn v (hv.trans (hu.trans ht'))
    have hone (u : Finset ι) (hu : u ⊆ t) (hcard : u.card ≤ 1) : truncated (total C.site a b) (ordered C.site a b) (∑ i ∈ u, C.term i) = 0 := by
      refine (key a b u (hu.trans ht')).mp ?_
      by_cases hc : C.Covers a b u
      · exact h₁ a b hma hab hbn u (hu.trans ht') (fun i hi => hit i (hu hi)) hcard hc
      · exact hcut u hu hc
    rw [key a b t ht',← zero_add (∑ i ∈ t, C.term i)]
    refine (truncated_degree _ _).sum_zero 0 C.term t fun u hu hcard => ?_
    rw [zero_add]
    rcases Nat.lt_or_ge u.card 2 with h | h
    · exact hone u hu (by omega)
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (le_antisymm hcard h)
    by_cases hc : C.Covers a b {i,j}
    · have hi : i ∈ t := hu (mem_insert_self i _)
      have hj : j ∈ t := hu (mem_insert_of_mem (mem_singleton_self j))
      have k₁ := hone {i} (singleton_subset_iff.mpr hi) (by simp)
      have k₂ := hone {j} (singleton_subset_iff.mpr hj) (by simp)
      have k₃ := hone ∅ (empty_subset _) (by simp)
      rw [sum_singleton] at k₁ k₂
      rw [sum_empty] at k₃
      rw [sum_pair hij,truncated_pair,k₁,k₂,k₃,add_zero,sub_zero,zero_add]
      refine h₂ a b hma hab hbn i (ht' hi) j (ht' hj) hij (hit i hi) (hit j hj) fun k hak hkb => ?_
      obtain ⟨l,hl,hk⟩ := mem_biUnion.mp (hc (mem_Ioo.mpr ⟨hak,hkb⟩))
      rcases mem_insert.mp hl with rfl | hl
      · exact .inl (mem_Ioo.mp hk)
      · cases mem_singleton.mp hl
        exact .inr (mem_Ioo.mp hk)
    · exact (key a b _ (hu.trans ht')).mp (hcut _ hu hc)

end Chain
end Kpz.Yangian.Corrected
