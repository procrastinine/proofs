module

public import Mbl.Localization.Anderson

/-!
# Local dependence on conserved labels

When the coefficients of a hopping problem depend on frozen spins,
the number of sectors can grow exponentially in the entire volume.
A two-window resonance only tests the coefficients inside those two
windows. Counting their possible restrictions costs an exponential
in the radius, independently of the length of the chain.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

variable {I Ω α : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ}
    {i j : I} {A B : Matrix I I ℝ} {S : Finset I}

/-- Equality of compressed matrices on a prescribed region. -/
def SameOn (S : Finset I) (A B : Matrix I I ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, A i j = B i j

theorem SameOn.principal_eq (h : SameOn S A B) (x : I → ℝ) (z : ℝ) :
    principal A S x z = principal B S x z := by
  rw [Localization.principal_eq, Localization.principal_eq]
  have he : (A + diagonal x).submatrix (fun i : S => i.val) (fun i : S => i.val) =
      (B + diagonal x).submatrix (fun i : S => i.val) (fun i : S => i.val) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, h i i.prop j j.prop]
  rw [he]

/-- A bound on the number of different pairs of compressed backgrounds.
The sector index itself can be infinite. -/
def PatternBound (p : I → ℤ) (A : Ω → Matrix I I ℝ) (K : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∃ F : Finset (Matrix I I ℝ), F.card ≤ K ^ (radius p i j + 1) ∧
    ∀ τ, ∃ B ∈ F, SameOn (window (distance p i) (radius p i j)) (A τ) B ∧
      SameOn (window (distance p j) (radius p i j)) (A τ) B

/-- A row of the hopping matrix depends only on labels within distance R.
Both its diagonal shift and its hopping amplitudes may depend on them. -/
def LocalBackground (p : I → ℤ) (A : (I → α) → Matrix I I ℝ) (R : ℕ) : Prop :=
  ∀ (τ υ : I → α) (i : I), (∀ j, distance p i j ≤ R → τ j = υ j) → ∀ k, A τ i k = A υ i k

/-- Uniform per-radius cost for an alphabet of conserved labels. -/
def patternCost (α : Type*) [Fintype α] (R : ℕ) : ℕ :=
  Fintype.card α ^ (4 * (R + 1))

variable {R r : ℕ} {F : (I → α) → Matrix I I ℝ}

omit [DecidableEq I] in
theorem LocalBackground.restrict (h : LocalBackground p F R) {τ υ : I → α}
    (he : ∀ k ∈ window (distance p i) (r + R), τ k = υ k) :
    SameOn (window (distance p i) r) (F τ) (F υ) := by
  intro j hj k _
  apply h τ υ j _ k
  intro l hl
  exact he l (mem_window.mpr ((distance_triangle p _ _ _).trans
    (Nat.add_le_add (mem_window.mp hj) hl)))

theorem pair_outer_card (hp : Function.Injective p) (i j : I) (r R : ℕ) :
    (window (distance p i) (r + R) ∪ window (distance p j) (r + R)).card ≤
      4 * (R + 1) * (r + 1) := by
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
    (window_card hp _ _) (window_card hp _ _)).trans ?_)
  nlinarith

/-- Every finite-range dependence on a finite alphabet of frozen spins
satisfies a volume-independent pattern bound. -/
theorem LocalBackground.patterns [Fintype α] [Nonempty α] (h : LocalBackground p F R)
    (hp : Function.Injective p) : PatternBound p F (patternCost α R) := by
  classical
  intro i j _
  let r := radius p i j
  let S := window (distance p i) (r + R) ∪ window (distance p j) (r + R)
  let extend (τ : S → α) := fun k : I => if hk : k ∈ S then τ ⟨k, hk⟩ else Classical.arbitrary α
  let G := fun τ : S → α => F (extend τ)
  refine ⟨Finset.univ.image G, Finset.card_image_le.trans ?_, fun τ => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, patternCost, ← pow_mul]
    exact pow_le_pow_right₀ (Nat.succ_le_of_lt Fintype.card_pos) (pair_outer_card hp i j r R)
  · let υ := fun k : S => τ k
    have he (k : I) (hk : k ∈ S) : τ k = extend υ k := by simp [extend, hk, υ]
    refine ⟨G υ, Finset.mem_image.mpr ⟨υ, Finset.mem_univ _, rfl⟩,
      h.restrict (υ := extend υ) ?_, h.restrict (υ := extend υ) ?_⟩
    · exact fun k hk => he k (Finset.mem_union_left _ hk)
    · exact fun k hk => he k (Finset.mem_union_right _ hk)

end Mbl.Localization
