module

public import Mbl.Jacobi.Matrix
public import Mbl.Probability.PowerLaw

/-!
# Denominator products for the Jacobi recursion

Starting from the smallest interval, every extension brings in a new
endpoint. The product already formed is unchanged by resampling the new
field. Its lower-tail estimate can therefore be transferred to the longer
product. The same proof works for a correlated disorder law.
-/

@[expose] public section
noncomputable section

open Finset Function MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi

open Probability

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} {ρ β s : ℝ}

/-- The value of F is unchanged by resampling the field at p. -/
def Ignores (F : (Fin n → ℝ) → ℝ) (p : Fin n) : Prop :=
  ∀ x t, F (update x p t) = F x

private lemma gap_tail (hμ : ∀ p, ConditionalBound μ p (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : s < β) {F : (Fin n → ℝ) → ℝ}
    (hm : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hF : LowerTail μ F s C)
    (p q : Fin n) (hpq : p ≠ q) (hnew : Ignores F p ∨ Ignores F q) :
    LowerTail μ (fun x => F x * min 1 |x p - x q|) s (tailCost ρ β s * C) := by
  have aux (i j : Fin n) (hne : i ≠ j) (h : Ignores F i) :
      LowerTail μ (fun x => F x * min 1 |x i - x j|) s (tailCost ρ β s * C) := by
    refine (hμ i).transfer_gap hρ hs hC hF hm (by fun_prop) h ?_
    intro x
    exact ⟨x j, fun t => by simp [h x t, update_of_ne hne.symm]⟩
  rcases hnew with h | h
  · exact aux p q hpq h
  · simpa only [abs_sub_comm] using aux q p hpq.symm h

private theorem path_tail_aux (hμ : ∀ p, ConditionalBound μ p (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : s < β) {F : (Fin n → ℝ) → ℝ}
    (hm : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hF : LowerTail μ F s C)
    (i j : ℕ) (hij : i < j)
    (hout : ∀ p, site p < i ∨ j < site p → Ignores F p)
    (hnew : (∀ p, site p = i → Ignores F p) ∨ (∀ p, site p = j → Ignores F p))
    (k : ℕ) (b : Fin k → Bool) :
    LowerTail μ (fun x => F x * pathWeight (extend x) n i j k b) s
      (tailCost ρ β s ^ k * C) := by
  induction k generalizing F C i j with
  | zero => simpa [pathWeight]
  | succ k ih =>
    by_cases h : 1 ≤ i ∧ j ≤ n
    · obtain ⟨p, rfl⟩ := exists_site h.1 (hij.le.trans h.2)
      obtain ⟨q, rfl⟩ := exists_site (n := n) (i := j) (by omega) h.2
      have hpq : p ≠ q := fun e => hij.ne (congrArg site e)
      let G := fun x => F x * min 1 |x p - x q|
      have hmG : Measurable G := by unfold G; fun_prop
      have hG : LowerTail μ G s (tailCost ρ β s * C) := by
        apply gap_tail hμ hρ hs hm hC hF p q hpq
        exact hnew.imp (fun h => h p rfl) fun h => h q rfl
      have hGfix (u) (hu : site u < site p ∨ site q < site u) : Ignores G u := by
        have hp : p ≠ u := fun he => by subst u; omega
        have hq : q ≠ u := fun he => by subst u; omega
        intro x t
        simp [G, hout u hu x t, update_of_ne hp, update_of_ne hq]
      have hc := mul_nonneg (zero_le_one.trans (one_le_tailCost hρ hs)) hC
      simp only [pathWeight, h, and_self, ite_true, gap, extend_site, ← mul_assoc]
      rw [pow_succ, mul_assoc]
      split
      · exact ih hmG hc hG (site p - 1) (site q) (by omega)
          (fun u hu => hGfix u (by omega)) (Or.inl fun u hu => hGfix u (by omega)) _
      · exact ih hmG hc hG (site p) (site q + 1) (by omega)
          (fun u hu => hGfix u (by omega)) (Or.inr fun u hu => hGfix u (by omega)) _
    · simp only [pathWeight, h, ite_false, mul_one]
      exact hF.mono (le_mul_of_one_le_left hC (one_le_pow₀ (one_le_tailCost hρ hs)))

/-- The product along each specified path has a lower-tail estimate with
any exponent strictly below that of the one-field law. -/
theorem path_tail [IsProbabilityMeasure μ] (hμ : ∀ p, ConditionalBound μ p (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (i j : ℕ) (hij : i < j) (k : ℕ) (b : Fin k → Bool) :
    LowerTail μ (fun x => pathWeight (extend x) n i j k b) s (tailCost ρ β s ^ k) := by
  simpa only [one_mul, mul_one] using path_tail_aux hμ hρ hsβ measurable_const
    zero_le_one (lowerTail_one hs) i j hij (fun _ _ _ _ => rfl)
      (Or.inl fun _ _ _ _ => rfl) k b

/-- All products required to recover the first off-diagonal. Each path
starts at an edge and has at most n steps. -/
def GoodPaths (x : Fin n → ℝ) (ω : ℝ) : Prop :=
  ∀ i, 1 ≤ i → i + 1 ≤ n → Nested (extend x) n i (i + 1) n ω

/-- Simultaneous control of all the products used by the deterministic
recursion. The binary words already account for every possible route. -/
theorem goodPaths_measure [IsProbabilityMeasure μ] (hμ : ∀ p, ConditionalBound μ p (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    {ω : ℝ} (hω : 0 < ω) :
    μ {x | ¬ GoodPaths x ω} ≤ powerLaw ((4 * tailCost ρ β s) ^ n) s ω := by
  let J := Fin n × (Fin n → Bool)
  let E (p : J) := {x : Fin n → ℝ |
    pathWeight (extend x) n (site p.1) (site p.1 + 1) n p.2 ≤ ω}
  have hsub : {x | ¬ GoodPaths x ω} ⊆ ⋃ p, E p := by
    intro x hx
    by_contra h
    apply hx
    intro i hi hin b
    obtain ⟨p, rfl⟩ := exists_site hi (show i ≤ n by omega)
    exact le_of_not_ge fun he => h (Set.mem_iUnion.mpr ⟨(p, b), he⟩)
  have hcard : (Fintype.card J : ℝ) ≤ 4 ^ n := by
    simp only [J, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    have hn : n * 2 ^ n ≤ (4 : ℕ) ^ n := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    exact_mod_cast hn
  have hcost : 0 ≤ tailCost ρ β s := zero_le_one.trans (one_le_tailCost hρ hsβ)
  calc
    _ ≤ ∑ p, μ (E p) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : J, powerLaw (tailCost ρ β s ^ n) s ω := by
      refine sum_le_sum fun p _ => ?_
      exact path_tail hμ hρ hs hsβ (site p.1) (site p.1 + 1) (by omega) n p.2 ω hω
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, powerLaw, powerLaw, mul_pow,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))

end Mbl.Jacobi
