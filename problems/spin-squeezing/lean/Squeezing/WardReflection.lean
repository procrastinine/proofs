module

public import Squeezing.WardSources

@[expose] public section

/-!
# Reflection estimates for axial susceptibility

A cut deletes a set of crossing coefficients before the two halves are
reflected. One may also have to change some other coefficients to realize
this deletion using available spin interactions. If the change is small
as a linear map, a sum of the estimates over cuts closes the argument.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity Filter
open scoped InnerProductSpace Topology

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {I : Type*} [Fintype I]

/-- Half the sum of squared norms of the reflected configurations. -/
def reflected (l r : A) : ℝ := (‖l‖^2 + ‖r‖^2)/2

/-- A partition of the crossing fields. The two reflected configurations
may have a common correction D applied to the erased coefficients. -/
structure Cuts (I A : Type*) [Fintype I] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (δ : ℝ) where
  erase : I → A → A
  left : I → A → A
  right : I → A → A
  correction : A →L[ℝ] A
  small : ‖correction‖ ≤ δ
  partition : ∀ a, ∑ i, erase i a = a
  square : ∀ a, ∑ i, ‖erase i a‖^2 = ‖a‖^2
  equation : ∀ i a, reflected (left i a) (right i a) =
    ‖a - (erase i a + correction (erase i a))‖^2

/-- The amount gained by summing over cuts. -/
def loss (δ : ℝ) : ℝ := 1 - 4*δ - δ^2

variable {δ : ℝ}

/-- The correction can have a component on the same cut. -/
theorem Cuts.contraction (c : Cuts I A δ) (a : A) (ha : ‖a‖ = 1) :
    ∑ i, reflected (c.left i a) (c.right i a) ≤ (Fintype.card I : ℝ) - loss δ := by
  let D := c.correction
  have hd : ∀ v, ‖D v‖ ≤ δ*‖v‖ := fun v =>
    (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right c.small (norm_nonneg _))
  have htail (v : A) : ‖v + D v‖^2 ≤ (1+δ)^2 * ‖v‖^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    linarith only [hd v]
  have hinner : -δ ≤ inner ℝ a (D a) := by
    have h := (abs_real_inner_le_norm a (D a)).trans (mul_le_mul_of_nonneg_left
      (hd a) (norm_nonneg _))
    simpa [ha] using! (abs_le.mp h).1
  have hsum : ∑ i, (c.erase i a + D (c.erase i a)) = a + D a := by
    rw [Finset.sum_add_distrib, ← map_sum, c.partition]
  calc
    _ ≤ ∑ i, (‖a‖^2 - 2 * inner ℝ a (c.erase i a + D (c.erase i a)) +
          (1+δ)^2 * ‖c.erase i a‖^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [c.equation, norm_sub_sq_real]
      exact add_le_add_right (htail _) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hsum,
        inner_add_right, real_inner_self_eq_norm_sq, ← Finset.mul_sum, c.square, ha, loss]
      linarith only [hinner]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {H : V →L[ℂ] V} {Z : A → V →L[ℂ] V} {ψ : V} {E S L Δ C ε : ℝ}

/-- For each cut the original tangent vector is compared with arbitrary
reflected states, using any common upper bound for their responses. -/
def ReflectionEstimate (c : Cuts I A δ) (H : V →L[ℂ] V) (Z : A → V →L[ℂ] V)
    (E : ℝ) (ψ : V) (L Δ C ε : ℝ) : Prop :=
  ∀ S, ResponseBound H Z E ψ S → ∀ (i : I) (a : A), ‖a‖ = 1 →
    ∀ z : V, inner ℂ ψ z = 0 → ‖z‖ ≤ 2*L/Δ →
      response H (Z a) E ψ z ≤ S * reflected (c.left i a) (c.right i a) +
        C * ‖c.erase i a‖^2 + ε

/-- The error ε is charged once per cut. The cost C of the erased
coefficients is charged only once in total, independent of the lattice. -/
theorem reflected_response [Nonempty I] (c : Cuts I A δ)
    (s : Sources Z ψ L) (g : Ground H E ψ) (hΔ : 0 < Δ) (gap : Gap H E ψ Δ)
    (hd : 0 < loss δ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hr : ReflectionEstimate c H Z E ψ L Δ C ε) :
    ResponseBound H Z E ψ ((C + Fintype.card I * ε) / loss δ) := by
  obtain ⟨S, hS, hopt⟩ := optimal_response s g hΔ gap
  let M := (Fintype.card I : ℝ)
  have hM : 1 ≤ M := by
    unfold M
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := I)))
  have hM' : 0 < M := by linarith
  have hd0 := (norm_nonneg _).trans c.small
  have hl : 0 ≤ M - loss δ := by unfold loss; nlinarith
  have hs := hS.1
  have h : S ≤ (S*(M-loss δ) + C + M*ε)/M := by
    apply hopt
    refine response_of_unit s g hΔ gap (by positivity) ?_
    intro a ha z hz hw
    apply (le_div_iff₀ hM').mpr
    have ht := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => hr S hS i a ha z hz hw)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, c.square, ha] at ht
    have hu := mul_le_mul_of_nonneg_left (c.contraction a ha) hs
    unfold M
    linarith only [ht, hu]
  have hs' : S ≤ (C + M*ε)/loss δ := by
    apply (le_div_iff₀ hd).mpr
    linarith only [(le_div_iff₀ hM').mp h]
  exact ⟨hs.trans hs', fun a z => (hS.2 a z).trans (mul_le_mul_of_nonneg_right hs' (sq_nonneg _))⟩

theorem reflected_susceptibility [Nonempty I] (c : Cuts I A δ)
    (s : Sources Z ψ L) (g : Ground H E ψ) (hΔ : 0 < Δ) (gap : Gap H E ψ Δ)
    (hd : 0 < loss δ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hr : ReflectionEstimate c H Z E ψ L Δ C ε) (a : A) :
    SusceptibilityBound H (Z a) E (2*((C + Fintype.card I * ε) / loss δ * ‖a‖^2)) :=
  (reflected_response c s g hΔ gap hd hC hε hr).susceptibility s g hΔ gap a

end Squeezing.Ward
