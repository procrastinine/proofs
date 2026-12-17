import Kpz.Yangian.BlockExchange

/-!
# Restricting an exchange to an invariant subspace

Only a left inverse on the subspace is required. The complementary
subspace need not be invariant.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped BigOperators

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {J : Matrix ι κ ℂ} {P : Matrix κ ι ℂ} {U : Mat ι} {V : Mat κ}
  {A B D E : Fin N → Mat ι} {A' B' D' E' : Fin N → Mat κ}

omit [DecidableEq ι] [DecidableEq κ] in
lemma twist_restrict (ha : ∀ a, A a * J = J * A' a)
    (hb : ∀ a, B a * J = J * B' a) (a : Fin N) :
    twist G A B a * J = J * twist G A' B' a := by
  simp only [twist,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_assoc,hb,← Matrix.mul_assoc,ha,Matrix.mul_assoc]

omit [DecidableEq ι] in
lemma descend_equality {X Y : Mat ι} {x y : Mat κ} (hleft : P*J = 1)
    (hu : U*J = J*V) (hx : X*J = J*x) (hy : Y*J = J*y)
    (he : U*X = Y*U) : V*x = y*V := by
  have hl : J * (V*x) = J * (y*V) := by
    rw [← Matrix.mul_assoc,← hu,Matrix.mul_assoc,← hx,← Matrix.mul_assoc,he,Matrix.mul_assoc,hu,← Matrix.mul_assoc,hy,Matrix.mul_assoc]
  simpa only [← Matrix.mul_assoc,hleft,Matrix.one_mul] using congrArg (P * ·) hl

omit [DecidableEq ι] in
theorem BlockExchange.descend (h : BlockExchange G A D B E U)
    (hleft : P*J = 1) (hu : U*J = J*V)
    (ha : ∀ a, A a * J = J * A' a) (hd : ∀ a, D a * J = J * D' a)
    (hb : ∀ a, B a * J = J * B' a) (he : ∀ a, E a * J = J * E' a) :
    BlockExchange G A' D' B' E' V := by
  constructor
  · intro a
    have ht : (A a + B a) * J = J * (A' a + B' a) := by rw [Matrix.add_mul,ha,hb,Matrix.mul_add]
    exact descend_equality hleft hu ht ht (h.spin a).eq
  · intro a
    refine descend_equality hleft hu ?_ ?_ (h.order a)
    · rw [Matrix.add_mul,Matrix.add_mul,hd,he,twist_restrict ha hb,Matrix.mul_add,Matrix.mul_add]
    · rw [Matrix.sub_mul,Matrix.add_mul,hd,he,twist_restrict ha hb,Matrix.mul_sub,Matrix.mul_add]

end Kpz.Yangian
