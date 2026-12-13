module

public import Kpz.Profile.WaveSquareSynthesis
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The telescoping maps and the quotient factorization

All quotient spaces are represented in the ambient Euclidean space,
using orthogonal representatives. In each interval an input first
passes to the quotient, then traverses the two drift-normalized
segments, and finally lifts from the quotient. Only the lift on the
transported subspace is needed.
-/

@[expose] public section

noncomputable section

open Matrix Real
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

/-- The two one-sided inverses R₀ and B, the intersection projection J,
the source and target projections E and E', the adjoint source F, the
two quotient maps X and Y, the inverse L on the target, and the two
normalized segment maps M and N with their common drift factor. -/
structure Split (n m : ℕ) where
  R₀ : Fin (m+1) → Operator n
  B : Fin (m+1) → Operator n
  J : Fin (m+1) → Operator n
  E : Fin m → Operator n
  E' : Fin m → Operator n
  F : Fin m → Operator n
  X : Fin m → Operator n
  Y : Fin m → Operator n
  L : Fin m → Operator n
  M : Fin m → Operator n
  N : Fin m → Operator n
  factor : Fin m → ℂ

namespace Split

variable {n m : ℕ} (S : Split n m) {W : Operator n} {A : ℝ}

def R (j : Fin (m+1)) := S.R₀ j + S.J j * S.B j

def C (i : Fin m) := S.R i.succ - S.R i.castSucc

def price (j : Fin (m+1)) := ‖S.R₀ j‖ + ‖S.B j‖

def size (i : Fin m) :=
  (‖S.X i * S.E i‖ * ‖S.L i‖) * (‖S.M i‖ * ‖S.N i‖) *
    (S.price i.succ + S.price i.castSucc)

lemma size_nonneg (i : Fin m) : 0 ≤ S.size i := by unfold size price; positivity

/-- Local identities suffice. There is no norm condition on the
whole loop or on its action on the intervals. -/
structure Valid (W : Operator n) (A : ℝ) : Prop where
  intersection : Planes S.J
  target : Planes S.E'
  source : Planes S.F
  first : S.R 0 = 0
  last : S.R (Fin.last m) = 1
  image : ∀ i, S.E i * S.C i = S.C i
  support : ∀ i, S.C i * S.F i = S.C i
  transport : ∀ i, S.E' i * (W * S.E i) = W * S.E i
  lift : ∀ i, (S.L i * S.Y i) * S.E' i = S.E' i
  quotient : ∀ i, S.Y i * (W * S.E i) =
    (S.factor i • (S.M i * S.N i)) * (S.X i * S.E i)
  drift : ∀ i, ‖S.factor i‖ ≤ exp A

variable {S}

namespace Valid

lemma reconstruct (h : S.Valid W A) : W = ∑ i, W * S.C i := by
  have h₀ := Fin.sum_univ_succ S.R
  have h₁ := Fin.sum_univ_castSucc S.R
  rw [h.first,zero_add] at h₀
  rw [h.last] at h₁
  rw [← Finset.mul_sum]
  unfold C
  rw [Finset.sum_sub_distrib,← h₀,h₁,add_sub_cancel_left,mul_one]

private lemma cost (h : S.Valid W A) (j : Fin (m+1)) : ‖S.R j‖ ≤ S.price j := by
  have hj := l2_opNorm_conjTranspose_mul_self (S.J j)
  rw [h.intersection.hermitian,h.intersection.idempotent] at hj
  have hn : ‖S.J j‖ ≤ 1 := by nlinarith only [hj]
  exact (norm_add_le _ _).trans (add_le_add_right
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)) _)

lemma target_image (h : S.Valid W A) (i : Fin m) :
    S.E' i * (W * S.C i) = W * S.C i := by
  have ht := congrArg (· * S.C i) (h.transport i)
  simpa only [mul_assoc,h.image] using ht

private lemma factorization (h : S.Valid W A) (i : Fin m) :
    W * S.C i = S.L i * ((S.factor i • (S.M i * S.N i)) * (S.X i * S.E i)) * S.C i := by
  rw [← h.quotient,← mul_assoc,← h.transport i,← mul_assoc,h.lift,h.transport,mul_assoc,h.image]

lemma block (h : S.Valid W A) (i : Fin m) : ‖W * S.C i‖ ≤ exp A * S.size i := by
  have hc : ‖S.C i‖ ≤ S.price i.succ + S.price i.castSucc :=
    (norm_sub_le _ _).trans (add_le_add (h.cost _) (h.cost _))
  have hn : ‖S.factor i • (S.M i * S.N i)‖ ≤ exp A * (‖S.M i‖ * ‖S.N i‖) := by
    rw [norm_smul]
    exact mul_le_mul (h.drift i) (norm_mul_le _ _) (norm_nonneg _) (exp_pos _).le
  rw [h.factorization]
  apply (norm_mul_le _ _).trans
  have hd := (norm_mul_le _ (S.X i * S.E i)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have he := (norm_mul_le (S.L i) _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  apply (mul_le_mul he hc (norm_nonneg _) (by positivity)).trans_eq
  unfold size
  ring

theorem bound (h : S.Valid W A) :
    ‖W‖ ≤ 1/2 * (row S.E' + row S.F) * (exp A * (⨆ i, S.size i)) := by
  have hn := Real.iSup_nonneg S.size_nonneg
  refine h.target.assemble h.source h.reconstruct h.target_image
    (fun i => by rw [mul_assoc,h.support]) (by positivity) ?_
  intro i
  exact (h.block i).trans (mul_le_mul_of_nonneg_left
    (le_ciSup (Set.finite_range S.size).bddAbove i) (exp_pos _).le)

end Valid

end Split

end Kpz.Profile.UniformColour.Certificate.Square
