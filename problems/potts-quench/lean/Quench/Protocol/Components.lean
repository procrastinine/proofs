module

public import Quench.Protocol.Density

/-!
# Two decompositions of the same positive form

The masses need not be probabilities. Comparing the two binary
mixtures bounds the entropy cost of any one component in terms of
the other decomposition. This is the estimate needed for sums and
differences of purifications.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

namespace State

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ σ A B C D : Density H} {p q r s : ℝ}

def binary (A B : Density H) (i : Bool) := if i then A else B

def fractions (p q : ℝ) (i : Bool) := if i then p/(p+q) else q/(p+q)

theorem binary_mixture [FiniteDimensional ℂ H] (A B : Density H) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < p+q) :
    ∃ σ, Mixture σ (fractions p q) (binary A B) := by
  apply mixture_exists
  · intro i
    unfold fractions
    split <;> positivity
  rw [Fintype.sum_bool]
  simp only [fractions,ite_true,Bool.false_eq_true,ite_false,← add_div,div_self ht.ne']

theorem binary_upper (hm : Mixture σ (fractions p q) (binary A B))
    (hρ : ρ.Faithful) (hp : 0 < p+q) :
    p * A.relative ρ ≤ (p+q) * σ.relative ρ + (p+q) * Real.log 2 := by
  have h := hm.component hρ true
  simp only [binary,fractions,ite_true,Fintype.card_bool,Nat.cast_ofNat] at h
  rw [div_mul_eq_mul_div,(div_le_iff₀ hp)] at h
  linarith

theorem binary_lower (hm : Mixture σ (fractions p q) (binary A B))
    (ρ : Density H) (hp : 0 < p+q) :
    (p+q) * σ.relative ρ ≤ p * A.relative ρ + q * B.relative ρ := by
  have h := hm.convex ρ
  simp only [Fintype.sum_bool,binary,fractions,ite_true,Bool.false_eq_true,ite_false,
    div_mul_eq_mul_div,← add_div] at h
  rw [le_div_iff₀ hp] at h
  linarith

theorem component_le [FiniteDimensional ℂ H] (hρ : ρ.Faithful) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : p+q = r+s)
    (he : ∀ x, p * A.diagonal x + q * B.diagonal x = r * C.diagonal x + s * D.diagonal x) :
    p * A.relative ρ ≤ r * C.relative ρ + s * D.relative ρ + (r+s) * Real.log 2 := by
  rcases (add_nonneg hp hq).eq_or_lt with h|h
  · have h₁ : p = 0 := by linarith
    have h₂ : r = 0 := by linarith
    have h₃ : s = 0 := by linarith
    simp [h₁,h₂,h₃]
  obtain ⟨σ,hm⟩ := binary_mixture C D hr hs (h.trans_eq ht)
  have hn : Mixture σ (fractions p q) (binary A B) := by
    obtain ⟨τ,hτ⟩ := binary_mixture A B hp hq h
    refine ⟨hτ.nonnegative,hτ.total,fun x => ?_⟩
    rw [hm.diagonal]
    simp only [Fintype.sum_bool,binary,fractions,ite_true,Bool.false_eq_true,ite_false,
      div_mul_eq_mul_div,← add_div,ht,he]
  have hu := binary_upper hn hρ h
  rw [ht] at hu
  exact hu.trans (add_le_add (binary_lower hm ρ (h.trans_eq ht)) le_rfl)

theorem relative_le_of_diagonal (ρ : Density H) (h : ∀ x, A.diagonal x = B.diagonal x) :
    A.relative ρ ≤ B.relative ρ := by
  have hm : Mixture A (fun _ : Unit => 1) (fun _ => B) := by
    exact ⟨fun _ => zero_le_one,by simp,fun x => by simp [h]⟩
  simpa using hm.convex ρ

theorem relative_eq_of_diagonal (ρ : Density H) (h : ∀ x, A.diagonal x = B.diagonal x) :
    A.relative ρ = B.relative ρ :=
  le_antisymm (relative_le_of_diagonal ρ h) (relative_le_of_diagonal ρ fun x => (h x).symm)

end State

end Quench.Protocol
end
