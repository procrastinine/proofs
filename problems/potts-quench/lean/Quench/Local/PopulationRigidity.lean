module

public import Quench.Local.BathWords
public import Quench.Local.BathCancellation
public import Quench.Local.SingleSpin

/-!
# Single-site necessity from real pulse derivatives

Use a pin of the measured spin, factorization of its two neighbours
in the compressed thermal state, and faithfulness of their marginal states.
No equality of either right marginal is assumed. The conclusion forces the
potential and phase relation or a completely unchanged outgoing bond.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open Matrix
namespace Control

variable {C A B : Type*} [Fintype C] [DecidableEq C]
    [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    {H : Blocks C A} {K : Blocks C B} {a a' : A} {b b' : B} {i j k : C}

open ComplexConjugate Flip

def difference (H : Blocks C A) (p i : C) := -(H i i - H p p)

omit [Fintype C] [DecidableEq C] [Algebra ℂ A] in
theorem gap_neg (X : C → A) (l : List C) :
    gap (fun i => - X i) l = (-1 : A)^l.length * gap X l := by
  induction l with
  | nil => simp [gap]
  | cons i l ih =>
    change - X i * gap (fun i => - X i) l = _ * (X i * gap X l)
    rw [List.length_cons, pow_succ', ih, neg_mul, neg_mul, one_mul, neg_mul,
      ← mul_assoc (X i), ← mul_assoc ((-1 : A) ^ _), (Commute.neg_one_right _).pow_right _ |>.eq]

omit [Fintype C] [DecidableEq C] in
theorem gap_difference (H : Blocks C A) (p : C) (l : List C) (σ : A →ₗ[ℂ] ℂ) :
    σ (gap (difference H p) l) =
    (-1 : ℂ)^l.length * σ (gap (fun i => H i i - H p p) l) := by
  unfold difference
  rw [gap_neg, show (-1 : A)^l.length = algebraMap ℂ A ((-1 : ℂ)^l.length) by simp,
    ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Joint derivatives for all choices of free and driven intervals determine
the possible outgoing interactions. H and K act on the two full environments
with the probe spin singled out. -/
theorem population_rigidity {z : ℂ} (hz : z * conj z = 1) (U d : ℝ)
    (t : Triple C) (hc : Connected H K) {r : ℂ} (hr : r ≠ 0)
    {ρ : A →ₗ[ℂ] ℂ} {ρ' : B →ₗ[ℂ] ℂ}
    (he : Readings H K r (pin t.p ρ) (pin t.p ρ'))
    {f : List C → ℂ} (hf : f [] = 1)
    {σ τ : Matrix C C ℂ →ₗ[ℂ] ℂ}
    (hs : ∀ T, σ (star T * T) = 0 → T = 0) (ht : ∀ T, τ (star T * T) = 0 → T = 0)
    (u : Split ρ (difference H t.p) f (fun l => σ (gap (Y 0 U t.p) l)))
    (v : Split ρ' (difference K t.p) f (fun l => τ
      (gap (Y (z-1) ((d : ℂ) + (z-1) * conj (z-1)) t.p) l))) :
    (z = 1 ∧ d = U) ∨
      (U = Fintype.card C ∧ d = Fintype.card C - ‖z-1‖ ^ 2) := by
  apply single_spin hz U d t.pq.symm t.pr.symm t.qr hs ht
  apply u.cancel v hf 4
  intro l _
  rw [gap_difference, gap_difference, hc.diagonal_words t hr he t.pq l]
end Control

end Quench.LocalQuench
end
