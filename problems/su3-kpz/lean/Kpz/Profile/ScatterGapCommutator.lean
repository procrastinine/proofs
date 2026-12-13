import Kpz.Profile.ScatterGapSkew
import Kpz.Profile.ScatterGapCovariance

/-!
# Contracted commutators for a unitary quadratic gate
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Casimir Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {W S X : Tensor ι d} {ρ L : ℝ}

lemma Quadratic.unit_right (h : Quadratic W S ρ L) : W * Wᴴ = 1 := by
  apply flatten.injective
  rw [map_mul, map_one, mul_eq_one_comm, ← map_mul, h.unit, map_one]

lemma Quadratic.reverse (h : Quadratic W S ρ L) (M : Matrix ι ι ℂ) (p : Index d) :
    adM (block W p)ᴴ M =
      ∑ j, ∑ i, (W i p.2)ᴴ * adM M (W i j) * (W p.1 j)ᴴ := by
  let D := scalar (Fin d) M
  have he : Wᴴ * D - D * Wᴴ = Wᴴ * (D * W - W * D) * Wᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Wᴴ W, h.unit, Matrix.one_mul,
      ← Matrix.mul_assoc Wᴴ D W, Matrix.mul_assoc (Wᴴ * D), h.unit_right, Matrix.mul_one]
  have hc := congrArg (fun X => X p.2 p.1) he
  change (Wᴴ * D - D * Wᴴ) p.2 p.1 = (Wᴴ * (D * W - W * D) * Wᴴ) p.2 p.1 at hc
  rw [Matrix.sub_apply, scalar_left, scalar_right, Matrix.mul_apply] at hc
  refine hc.trans (sum_congr rfl fun j _ => ?_)
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.sub_apply, scalar_left, scalar_right]
  rfl

/-- After moving a gate to the other side of the trace, its commutator
has only two diagonal contributions. -/
lemma Quadratic.star_rtt (h : Quadratic W S ρ L) (a b c e : Fin d) :
    (ρ:ℂ) • adM (W a b)ᴴ (W c e) =
      (if c = a then (Wᴴ*S) b e else 0) -
      (if b = e then (S*Wᴴ) c a else 0) := by
  rw [h.reverse (W c e) (a,b)]
  have he : (Wᴴ*S) b e * (W*Wᴴ) c a - (Wᴴ*W) b e * (S*Wᴴ) c a =
      (if c = a then (Wᴴ*S) b e else 0) -
      (if b = e then (S*Wᴴ) c a else 0) := by
    rw [h.unit_right, h.unit, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [← he]
  have hc (i j : Fin d) : (ρ:ℂ) • ((W i b)ᴴ * adM (W c e) (W i j) * (W a j)ᴴ) =
      (W i b)ᴴ * (S i e * W c j - W i e * S c j) * (W a j)ᴴ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, h.rtt]
  simp only [smul_sum, hc,
    Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib]
  simp only [Matrix.mul_apply, mul_sum, sum_mul, conjTranspose_apply, Matrix.mul_assoc]
  rfl

def traceLeft (W : Tensor ι d) (ρ : ℝ) : Tensor ι d :=
  Matrix.of fun a f => ∑ b, (ρ:ℂ) • adM (W f b)ᴴ (W a b)

def traceRight (W : Tensor ι d) (ρ : ℝ) : Tensor ι d :=
  Matrix.of fun e b => ∑ a, (ρ:ℂ) • adM (W a e)ᴴ (W a b)

lemma Quadratic.traceLeft_eq (h : Quadratic W S ρ L) :
    traceLeft W ρ = scalar (Fin d) (∑ b, (Wᴴ*S) b b) - d • (S*Wᴴ) := by
  ext a f : 1
  simp only [traceLeft, of_apply, h.star_rtt, ite_true, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, Matrix.sub_apply, Matrix.smul_apply, scalar_apply, diagonal_apply]
  split_ifs <;> simp

lemma Quadratic.traceRight_eq (h : Quadratic W S ρ L) :
    traceRight W ρ = d • (Wᴴ*S) - scalar (Fin d) (∑ a, (S*Wᴴ) a a) := by
  ext e b : 1
  simp only [traceRight, of_apply, h.star_rtt, ite_true, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, Matrix.sub_apply, Matrix.smul_apply, scalar_apply, diagonal_apply]
  split_ifs <;> simp

lemma Quadratic.op_norm (h : Quadratic W S ρ L) : ‖flatten W‖ = 1 := by
  have he := l2_opNorm_conjTranspose_mul_self (flatten W)
  rw [flatten_adjoint, ← map_mul, h.unit, map_one, norm_one] at he
  nlinarith only [he,norm_nonneg (flatten W)]

lemma scalar_op_le (A : Matrix ι ι ℂ) :
    ‖flatten (scalar (Fin d) A)‖ ≤ ‖A‖ := by
  let f : Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix (ι × Fin d) (ι × Fin d) ℂ :=
    { auxHom ι (Fin d) with map_star' := fun x => (conjTranspose_auxHom x).symm }
  suffices h : flatten (scalar (Fin d) A) = f A from h ▸ NonUnitalStarAlgHom.norm_apply_le f A
  change _ = auxHom _ _ _
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [flatten_apply, scalar_apply, diagonal_apply, auxHom_apply, kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma site_sum_le (A : Tensor ι d) : ‖∑ a, A a a‖ ≤ d * ‖flatten A‖ := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun a _ => norm_block A a a)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul]

lemma Quadratic.product_norms (h : Quadratic W S ρ L) (hs : ‖flatten S‖ ≤ L) :
    ‖flatten (Wᴴ*S)‖ ≤ L ∧ ‖flatten (S*Wᴴ)‖ ≤ L := by
  have hw : ‖flatten Wᴴ‖ = 1 := by rw [← flatten_adjoint, l2_opNorm_conjTranspose,h.op_norm]
  rw [map_mul, map_mul]
  constructor
  · exact (norm_mul_le _ _).trans (by rw [hw,one_mul]; exact hs)
  · exact (norm_mul_le _ _).trans (by rw [hw,mul_one]; exact hs)

lemma Quadratic.trace_bounds (h : Quadratic W S ρ L) (hs : ‖flatten S‖ ≤ L) :
    ‖flatten (traceLeft W ρ)‖ ≤ 2*d*L ∧ ‖flatten (traceRight W ρ)‖ ≤ 2*d*L := by
  have h₁ (A : Tensor ι d) (ha : ‖flatten A‖ ≤ L) :
      ‖flatten (scalar (Fin d) (∑ a, A a a))‖ ≤ d * L :=
    (scalar_op_le _).trans ((site_sum_le _).trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)))
  have h₂ (A : Tensor ι d) (ha : ‖flatten A‖ ≤ L) :
      ‖flatten (d • A)‖ ≤ d * L := by
    rw [map_nsmul]
    exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
  obtain ⟨hu,hv⟩ := h.product_norms hs
  rw [h.traceLeft_eq,h.traceRight_eq,map_sub,map_sub,mul_assoc,two_mul]
  constructor
  · exact (norm_sub_le _ _).trans (add_le_add (h₁ _ hu) (h₂ _ hv))
  · exact (norm_sub_le _ _).trans (add_le_add (h₂ _ hu) (h₁ _ hv))

end Kpz.Profile.Scatter.Gap
