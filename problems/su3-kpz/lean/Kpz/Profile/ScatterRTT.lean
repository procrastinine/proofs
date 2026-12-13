import Kpz.Profile.ScatterRLL

/-!
# The exchange algebra for a product of two evaluation factors

Write a monic quadratic monodromy matrix as z² + z S + C. Its
coefficients satisfy the first three RTT commutator relations. We
derive these identities directly from the transposed matrix-unit Lie
brackets on each auxiliary space and commutation across spaces. In
particular, interchanging the two spaces leaves the relations intact.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Profile.Scatter

variable {d A : Type} [Fintype d] [DecidableEq d] [Ring A]

/-- Transposed matrix-unit brackets, also used for the adjoint action
of the linear coefficient on the constant coefficient. -/
def Brackets (X Y : Matrix d d A) : Prop :=
  ∀ i j k l, X i j * Y k l - Y k l * X i j =
    (if i = l then Y k j else 0) - (if k = j then Y i l else 0)

def Independent (X Y : Matrix d d A) : Prop :=
  ∀ i j k l, Commute (X i j) (Y k l)

lemma Independent.symm {X Y : Matrix d d A} (h : Independent X Y) : Independent Y X :=
  fun i j k l => (h k l i j).symm

structure RTT (S C : Matrix d d A) : Prop where
  linear : Brackets S S
  mixed : Brackets S C
  constant : ∀ i j k l,
    C i j * C k l - C k l * C i j = C k j * S i l - S k j * C i l

variable {X Y : Matrix d d A}

lemma Brackets.shift [Algebra ℂ A] (h : Brackets X X) (z : ℂ) :
    Brackets (X - z • 1) (X - z • 1) := by
  intro i j k l
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero]
  have he := h i j k l
  split_ifs at * <;> simp only [sub_zero, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_sub] <;> rw [← sub_eq_zero] <;> rw [← sub_eq_zero] at he <;>
    exact (by abel : _ = _) |>.trans he

lemma Brackets.extend {B : Type} [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (h : Brackets X X) (f : A →ₐ[ℂ] B) : Brackets (f.mapMatrix X) (f.mapMatrix X) := by
  intro i j k l
  simpa only [AlgHom.mapMatrix_apply, Matrix.map_apply, map_sub, map_mul, apply_ite f,
    map_zero] using congrArg f (h i j k l)

variable (hx : Brackets X X) (hy : Brackets Y Y) (hc : Independent X Y)
include hx hy hc

lemma product_linear : Brackets (X + Y) (X + Y) := by
  intro i j k l
  simp only [Matrix.add_apply, add_mul, mul_add]
  have ex := hx i j k l
  have ey := hy i j k l
  rw [(hc i j k l).eq, (hc k l i j).eq]
  split_ifs at * <;> exact (by abel : _ = _) |>.trans (congrArg₂ (· + ·) ex ey |>.trans (by abel))

lemma product_mixed : Brackets (X + Y) (X * Y) := by
  intro i j k l
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  have step (a : d) :
      (X i j + Y i j) * (X k a * Y a l) - X k a * Y a l * (X i j + Y i j) =
      ((if i = a then X k j else 0) - (if k = j then X i a else 0)) * Y a l +
      X k a * ((if i = l then Y a j else 0) - (if a = j then Y i l else 0)) := by
    rw [← hx i j k a, ← hy i j a l]
    simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, (hc i j a l).eq,
      ← mul_assoc (Y i j) (X k a), (hc k a i j).symm.eq]
    abel
  simp_rw [step]
  by_cases hk : k = j <;> by_cases hi : i = l <;>
    simp [hk, hi, sub_mul, mul_sub, ite_mul, mul_ite, sum_add_distrib, sum_sub_distrib]
  abel

omit hx hy in
private lemma product_commutator (i j k l a b : d) :
    X i a * Y a j * (X k b * Y b l) - X k b * Y b l * (X i a * Y a j) =
    (X i a * X k b - X k b * X i a) * Y a j * Y b l +
      X k b * X i a * (Y a j * Y b l - Y b l * Y a j) := by
  simp only [mul_assoc, sub_mul, mul_sub]
  rw [← mul_assoc (Y a j) (X k b), ← mul_assoc (Y b l) (X i a),
    (hc k b a j).symm.eq, (hc i a b l).symm.eq]
  simp only [mul_assoc]
  abel

lemma product_constant (i j k l : d) :
    (X * Y) i j * (X * Y) k l - (X * Y) k l * (X * Y) i j =
      (X * Y) k j * (X + Y) i l - (X + Y) k j * (X * Y) i l := by
  have he : (X * Y) i j * (X * Y) k l - (X * Y) k l * (X * Y) i j =
      ∑ a, ∑ b, ((X i a * X k b - X k b * X i a) * Y a j * Y b l +
        X k b * X i a * (Y a j * Y b l - Y b l * Y a j)) := by
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b a => X i a * Y a j * (X k b * Y b l))]
    simp only [← Finset.sum_sub_distrib, product_commutator hc]
  rw [he]
  unfold Brackets at hx hy
  simp_rw [hx, hy]
  simp only [sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun a b => if k = a then X i b * Y a j * Y b l else 0),
    Finset.sum_comm (f := fun a b => if a = l then X k b * X i a * Y b j else 0)]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ, ite_true]
  simp only [Matrix.mul_apply, Matrix.add_apply, add_mul, mul_add, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib]
  simp only [mul_assoc, (hc i l _ j).symm.eq, ← mul_assoc (Y k j) (X i _),
    (hc i _ k j).symm.eq]
  abel

theorem product_RTT : RTT (X + Y) (X * Y) :=
  ⟨product_linear hx hy hc, product_mixed hx hy hc, product_constant hx hy hc⟩

end Kpz.Profile.Scatter
