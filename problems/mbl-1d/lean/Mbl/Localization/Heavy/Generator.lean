module

public import Mbl.Localization.Heavy.Divisor
public import Mbl.Localization.Heavy.LocalRotation

/-!
# Removing transitions that change a field energy

A large diagonal field can have many repeated levels because it acts on
only part of the system. The generator divides by differences of distinct
field energies and vanishes on each degenerate block. Its support is local,
and its norm bound is independent of all level multiplicities.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory Mbl.Memory.ProductSystem Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


variable {I : Type*} {σ : I → Type*} {S T : Finset I}
    {D : Config σ → ℝ} {B : Op σ} {δ : ℝ}

/-- The field values depend only on the sites in S. -/
def FieldOn (D : Config σ → ℝ) (S : Finset I) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → D x = D y

lemma FieldOn.mono (hd : FieldOn D S) (hst : S ⊆ T) : FieldOn D T :=
  fun x y h => hd x y fun i hi => h i (hst hi)

/-- Self-adjoint generator of the rotation. -/
def generator (D : Config σ → ℝ) (B : Op σ) : Op σ :=
  divide D ((-Complex.I) • B)

lemma generator_hermitian (D : Config σ → ℝ) (hb : B.IsHermitian) :
    (generator D B).IsHermitian := by
  apply divide_hermitian
  rw [star_smul, hb.isSelfAdjoint.star_eq, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg, neg_smul, neg_neg]

theorem generator_local (hd : FieldOn D S) (hb : OnSites S B) :
    OnSites S (generator D B) := by
  exact (hb.smul _).divide_local (Subset.refl _) (fun _ _ _ _ _ _ hx hy =>
    congrArg₂ (· - ·) (hd _ _ hx) (hd _ _ hy))

variable [DecidableEq I] [Fintype I] [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]

/-- The energy-changing part of the interaction. -/
def transitions (D : Config σ → ℝ) (B : Op σ) := B - invariantPart 1 D B

lemma transitions_entry (D : Config σ → ℝ) (B : Op σ) (x y : Config σ) :
    transitions D B x y = if D x = D y then 0 else B x y := by
  by_cases h : D x = D y <;> simp [transitions, invariantPart, coords, h]

lemma transitions_hermitian (D : Config σ → ℝ) (hb : B.IsHermitian) :
    (transitions D B).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have he : star (B y x) = B x y := hb.apply x y
  by_cases h : D x = D y
  · simp [transitions_entry, h]
  · simp [transitions_entry, h, Ne.symm h, he]

theorem transitions_local (hd : FieldOn D S) (hb : OnSites S B) :
    OnSites S (transitions D B) where
  support x y he := hb.support x y fun h => he (by simp [transitions_entry,h])
  fixed g hg x y := by
    have he (x : Config σ) : D (relabel g x) = D x := hd _ _ fun i hi => hg i hi _
    rw [transitions_entry, transitions_entry, he, he, hb.fixed g hg]

theorem transitions_norm (D : Config σ → ℝ) (B : Op σ) :
    ‖transitions D B‖ ≤ 2 * ‖B‖ := by
  unfold transitions
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (pinching D B))

theorem generator_norm (hd : Spacing D δ) (hδ : 0 < δ) (B : Op σ) :
    ‖generator D B‖ ≤ 2 / δ * ‖B‖ := by
  refine (divided_norm (B := (-Complex.I) • B) hd hδ (fun _ _ => rfl)).trans_eq ?_
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]

/-- The exact commutator cancels precisely the transitions between
different levels of the field. -/
theorem generator_equation (D : Config σ → ℝ) (B : Op σ) :
    Complex.I • (generator D B * realDiag D - realDiag D * generator D B) =
      -transitions D B := by
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, realDiag, mul_diagonal,
    diagonal_mul, generator, divide, of_apply, Matrix.neg_apply, transitions_entry]
  by_cases h : D x = D y
  · simp [h]
  · have hn := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)
    rw [ite_eq_right h, mul_comm _ (D y : ℂ), ← sub_mul, ← Complex.ofReal_sub,
      ← neg_sub (D x) (D y), Complex.ofReal_neg, neg_mul, mul_div_cancel₀ _ hn]
    simp [← mul_assoc]

end Mbl.Localization.Heavy
