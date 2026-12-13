module

public import Mbl.Heisenberg.Thermal.Contraction

/-!
# Conditional independence after cutting two bonds

A Gibbs amplitude of the decoupled system is a product of two local
operators. Every test outside the isolated interval then gives the same
answer for an observable inside it. The ambient volume never changes.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset Mbl.LateTime
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {Λ S T : Finset ℤ} {P A B C U V : Op Λ} {L M : ℝ} {r : ℕ} {p : ℤ}

def Outside (S : Finset ℤ) {Λ : Finset ℤ} (A : Op Λ) : Prop :=
  ∃ T : Finset ℤ, Disjoint S T ∧ Supported T A

namespace Outside

lemma mono (h : Outside S A) (hT : T ⊆ S) : Outside T A := by
  obtain ⟨Q,hQ,hs⟩ := h
  exact ⟨Q,hQ.mono_left hT,hs⟩

lemma one (S : Finset ℤ) : Outside S (1 : Op Λ) :=
  ⟨∅, by simp, Supported.one _⟩

lemma pair (h : Outside S A) (h' : Outside S B) :
    ∃ T : Finset ℤ, Disjoint S T ∧ Supported T A ∧ Supported T B := by
  obtain ⟨Q,hQ,hs⟩ := h
  obtain ⟨R,hR,ht⟩ := h'
  exact ⟨Q ∪ R,Finset.disjoint_union_right.mpr ⟨hQ,hR⟩,
    hs.mono subset_union_left,ht.mono subset_union_right⟩

lemma commute (h : Outside S B) (ha : Supported S A) : Commute A B := by
  obtain ⟨_,hd,hb⟩ := h
  exact ha.commute hb hd

lemma mul (h : Outside S A) (h' : Outside S B) : Outside S (A*B) := by
  obtain ⟨T,ht,hA,hB⟩ := h.pair h'
  exact ⟨T,ht,hA.mul hB⟩

lemma star (h : Outside S A) : Outside S (Star.star A) := by
  obtain ⟨T,ht,hA⟩ := h
  exact ⟨T,ht,hA.star⟩

end Outside

def Separates (S : Finset ℤ) {Λ : Finset ℤ} (P : Op Λ) : Prop :=
  ∃ X Y : Op Λ, P = X * Y ∧ Supported S X ∧ Outside S Y

lemma numerator_product (hX : Supported S U) (hY : Outside S V)
    (ha : Supported S A) (hb : Outside S B) (hB : 0 ≤ B) :
    numerator (U*V) A B / (Fintype.card (Config Λ) : ℝ) =
      normalizedTrace (A * (U * star U)) * normalizedTrace (V*B*star V) := by
  obtain ⟨T,hT,hV⟩ := (hY.mul hb).mul hY.star
  have hc := hX.star.commute hV hT
  have hd := hV.trace_mul (ha.mul (hX.mul hX.star)) hT.symm
    (IsSelfAdjoint.of_nonneg (star_right_conjugate_nonneg hB V)).isHermitian
  rw [mul_comm, ← hd, normalizedTrace, trace_mul_comm]
  have he : U*V*B*star (U*V) = (U*star U)*(V*B*star V) := by
    rw [star_mul, mul_assoc U V, ← mul_assoc, mul_assoc U, mul_assoc U, ← hc.eq, mul_assoc U]
  rw [numerator_eq, he, ← mul_assoc A]

theorem Separates.probe (h : Separates S P) (hP : P ≠ 0)
    (ha : Supported S A) (hb : Outside S B) (ht : Test L B) :
    Thermal.probe P A B = Thermal.probe P A 1 := by
  rw [Thermal.probe,Thermal.probe,div_eq_div_iff (ht.mass_pos hP).ne' (mass_pos hP).ne']
  obtain ⟨U,V,rfl,hU,hV⟩ := h
  let D : ℝ := Fintype.card (Config Λ)
  have hp : D ≠ 0 := by unfold D; positivity
  apply (div_left_inj₀ (mul_ne_zero hp hp)).mp
  rw [← div_mul_div_comm,← div_mul_div_comm]
  unfold D mass
  rw [numerator_product hU hV ha hb ht.nonneg,
    numerator_product hU hV (Supported.one S) (Outside.one S) zero_le_one,
    numerator_product hU hV ha (Outside.one S) zero_le_one,
    numerator_product hU hV (Supported.one S) hb ht.nonneg]
  ring

lemma probe_mul (P A B V : Op Λ) :
    probe (P*V) A B = probe P A (V*B*star V) := by
  simp only [probe,numerator_eq,mass_eq,star_mul,mul_assoc]

end Mbl.Heisenberg.Thermal
