import Kpz.ThermalCurrent.VertexQuadratic

/-!
# Normalization of the quadratic gate

The two relations between W and Y make the real and imaginary
parts commute. Their squares sum to a scalar at every rapidity.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


lemma r_pos (s : ℕ) (hh : 0 < h) (u : ℝ) : 0 < r s h u := by
  have hg : 0 < (width s h)^2 - (h/6)^2 := by
    unfold width
    nlinarith [show 0 ≤ (s:ℝ) from by positivity]
  have hc : 0 ≤ c s h := by unfold c; positivity
  unfold r
  positivity

lemma r_sq (s : ℕ) (h u : ℝ) : (r s h u)^2 =
    u^4 + 2 * c s h * u^2 + ((width s h)^2 - (h/6)^2)^2 / 16 := by
  have hc : 0 ≤ c s h := by unfold c; positivity
  exact Real.sq_sqrt (by positivity)

lemma hermW : P.Wᴴ = P.W := by
  simp [W,shift,coupling,conjTranspose_sum,conjTranspose_kronecker,P.hermT,V.herm]

lemma hermY : P.Yᴴ = P.Y := by
  simp [Y,coupling,conjTranspose_sum,conjTranspose_kronecker,P.hermJ,V.herm]

lemma sq_comm : Commute (P.W^2) P.Y := by
  have ha : P.W * P.Y = -(P.Y * P.W) := eq_neg_of_add_eq_zero_left P.anti
  show P.W^2 * P.Y = P.Y * P.W^2
  rw [sq,Matrix.mul_assoc,ha,Matrix.mul_neg,← Matrix.mul_assoc,ha,Matrix.neg_mul,
    neg_neg,Matrix.mul_assoc]

private lemma complex_norm {A B : Mat α} (ha : Aᴴ = A) (hb : Bᴴ = B)
    (he : Commute A B) :
    (A + Complex.I • B)ᴴ * (A + Complex.I • B) = A^2 + B^2 := by
  simp only [conjTranspose_add,conjTranspose_smul,ha,hb,Complex.star_def,
    Complex.conj_I,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,smul_add,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,
    he.eq,sq]
  module

theorem L_left (u : ℝ) : (P.L u)ᴴ * P.L u = ((r s h u : ℂ)^2) • 1 := by
  unfold L
  rw [complex_norm]
  · have hy : P.Y^2 = (1/4:ℂ) •
        ((((width s h:ℂ)^2) • 1 - P.W^2) * (P.W^2 - (((h/6:ℝ):ℂ)^2) • 1)) :=
      P.square
    have he : P.W * P.Y + P.Y * P.W = 0 := P.anti
    rw [sq (((u:ℂ)^2 + c s h) • (1 : PairM α (Fin d)) -
      (1/2:ℂ) • P.W^2),sq ((u:ℂ) • P.W - P.Y)]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,← sq P.Y,hy,← sq P.W]
    conv_rhs => rw [← Complex.ofReal_pow,r_sq]
    unfold c
    push_cast
    linear_combination (norm := module) -(u:ℂ) • he
  · simp [P.hermW,conjTranspose_pow]
  · simp [P.hermW,P.hermY]
  · refine Commute.sub_left ?_ ?_
    · exact ((Commute.one_left _).smul_left _)
    exact ((Commute.sub_right ((Commute.refl P.W).pow_left 2 |>.smul_right _)
      P.sq_comm).smul_left _)

lemma normalized (u : ℝ) :
    (((r s h u : ℂ)⁻¹ • P.L u)ᴴ * ((r s h u : ℂ)⁻¹ • P.L u)) = 1 := by
  have hr : (r s h u : ℂ) ≠ 0 := by exact_mod_cast (r_pos s P.pos u).ne'
  rw [conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,P.L_left,smul_smul,smul_smul,
    ← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hr),one_smul]

def gate (u : ℝ) : Gate α d :=
  ⟨(r s h u : ℂ)⁻¹ • P.L u, P.normalized u, mul_eq_one_comm.mp (P.normalized u)⟩

lemma coupling_total {T J : Fin N → Mat α}
    (hv : ∀ a b, adM (T a) (J b) = Complex.I • ∑ e, (G.f a b e : ℂ) • J e) (a : Fin N) :
    Commute (coupling V J) (T a ⊗ₖ 1 + siteR V a) := by
  have he : adM (coupling V J) (T a ⊗ₖ 1) =
      ∑ b, ∑ c, (-Complex.I * G.f a b c) • (J c ⊗ₖ V.T b) := by
    simp only [ad_apply, coupling, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← mul_kronecker_mul, one_mul, mul_one]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← sub_kron,← neg_sub,← ad_apply,hv,← neg_smul,smul_kronecker,
      sum_kron,Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_kronecker,smul_smul]
  have hf : adM (coupling V J) (siteR V a) =
      ∑ b, ∑ c, (Complex.I * G.f a b c) • (J c ⊗ₖ V.T b) := by
    simp only [ad_apply, coupling, siteR, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib,← mul_kronecker_mul, one_mul, mul_one]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← kron_sub, V.comm, kronecker_smul, kron_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [kronecker_smul, smul_smul, G.f_cyc b a c]
  apply sub_eq_zero.mp
  rw [← ad_apply,map_add,he,hf]
  simp [neg_mul,neg_smul]

lemma W_total (a : Fin N) : Commute P.W (P.T a ⊗ₖ 1 + siteR V a) :=
  (coupling_total P.bracket a).add_left ((Commute.one_left _).smul_left _)

lemma Y_total (a : Fin N) : Commute P.Y (P.T a ⊗ₖ 1 + siteR V a) :=
  coupling_total P.vector a

lemma L_total (u : ℝ) (a : Fin N) : Commute (P.L u) (P.T a ⊗ₖ 1 + siteR V a) := by
  exact (((Commute.one_left _).smul_left _).sub_left
    (((P.W_total a).pow_left 2).smul_left _)).add_left
    ((((P.W_total a).smul_left _).sub_left (P.Y_total a)).smul_left _)

theorem rotate (u : ℝ) (a : Fin N) : Commute (P.gate u).R (P.T a ⊗ₖ 1 + siteR V a) :=
  (P.L_total u a).smul_left _

end Quadratic
end Kpz.ThermalCurrent
