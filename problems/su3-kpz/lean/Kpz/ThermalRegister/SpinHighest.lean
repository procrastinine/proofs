import Kpz.ThermalRegister.SpinBandTests

/-!
# A line at the top weight

The summed squared errors made by replacing the scaled generators
on the highest line by their means equal the difference between
the quadratic Casimir and the squared highest weight. Thus a fixed
negative grade in the Lie algebra is close to the negative band
on the tensor product.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

/-- Only the first moments on a one-dimensional projection are used. -/
structure WeightLine (A : Rep S.𝔤 α) (s : ℝ) (x : Fin N → ℝ) (H : Matrix α α ℂ) : Prop where
  herm : Hᴴ = H
  idem : H*H = H
  trace : Matrix.trace H = 1
  mean : ∀ a, ip H (A.T a * H) = s*x a

lemma WeightLine.norm (h : WeightLine A s x H) : hn H^2 = 1 := by
  rw [hn_sq,h.herm,h.idem,h.trace,Complex.one_re]

lemma WeightLine.act (h : WeightLine A s x H) :
    ip H (A.act x * H) = s*(x ⬝ᵥ x) := by
  simp only [Rep.act,Finset.sum_mul,smul_mul_assoc,ip_sum',ip_scale',h.mean,
    dotProduct,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma WeightLine.fluctuation (h : WeightLine A s x H) :
    ∑ a, hn (A.T a * H - ((s*x a:ℝ):ℂ) • H)^2 =
      N*A.cT-s^2*(x ⬝ᵥ x) := by
  have he (a : Fin N) :
      hn (A.T a * H - ((s*x a:ℝ):ℂ) • H)^2 =
        hn (A.T a * H)^2 - s^2*(x a*x a) := by
    rw [sq_sub,ip_scale',ip_comm,h.mean,hn_smul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs,h.norm]
    ring
  simp_rw [he]
  rw [sum_sub_distrib,left_sum A.herm (generator_casimir A),h.norm,mul_one,
    ← Finset.mul_sum,dotProduct]

lemma adjoint_norm (hb : IsAdjoint B) (a : Fin N) :
    hn (B.T a)^2 = S.𝔤.Cadj := by
  have ht := B.trace_orth a a
  rw [ntr,Fintype.card_fin,ite_eq_left rfl] at ht
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast S.N_pos.ne'
  rw [hn_sq,B.herm,← mul_inv_cancel_left₀ hn (trace _),ht,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.ofReal_re,adjoint_size hb]

lemma negative_residual (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N))
    (hp : B.act x * p = -p) (s : ℝ) (H : Matrix α α ℂ) :
    pairX A B * (H ⊗ₖ p) + (s:ℂ) • (H ⊗ₖ p) =
      ∑ a, (A.T a * H - ((s*x a:ℝ):ℂ) • H) ⊗ₖ (B.T a * p) := by
  have he : ∑ a, ((s*x a:ℝ):ℂ) • (H ⊗ₖ (B.T a * p)) = (s:ℂ) • (H ⊗ₖ (B.act x * p)) := by
    simp only [Rep.act,Finset.sum_mul,smul_mul_assoc,kron_sum,kronecker_smul,
      Finset.smul_sum,smul_smul,Complex.ofReal_mul]
  rw [hp,show H ⊗ₖ (-p) = -(H ⊗ₖ p) by
    ext; simp,smul_neg] at he
  simp only [pairX,Finset.sum_mul,← mul_kronecker_mul,sub_kron,smul_kronecker,
    sum_sub_distrib]
  rw [he,sub_neg_eq_add]

lemma negative_energy (h : WeightLine A s x H) (hb : IsAdjoint B)
    (hp : B.act x * p = -p) (hh : pᴴ=p) (hi : p*p=p) :
    hn (pairX A B * (H ⊗ₖ p) + (s:ℂ) • (H ⊗ₖ p))^2 ≤
      N*S.𝔤.Cadj*(N*A.cT-s^2*(x ⬝ᵥ x)) := by
  rw [negative_residual A B hp]
  apply (hn_sum_square _).trans
  rw [Fintype.card_fin,mul_assoc,← h.fluctuation]
  conv_rhs => arg 2; rw [Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  rw [hn_kron,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((projection_right hh hi _).trans_eq (adjoint_norm hb a)) (sq_nonneg _)

variable {I : Type} [Fintype I] {Q : PairSpectrum A B I} {D : ℝ} {g : I → ℤ}

theorem column_error (h : WeightLine A s x H) (hb : IsAdjoint B)
    (hp : B.act x * p = -p) (hh : pᴴ=p) (hi : p*p=p)
    (h₀ : ∀ i, -1 ≤ g i ∧ g i ≤ 1) (h₂ : ∀ j, |Q.x j - (g j:ℝ)*s| ≤ D)
    (hd : 0 ≤ D) (hs : 4*D ≤ s) :
    s^2 * hn (H ⊗ₖ p - band Q g (-1)*(H ⊗ₖ p))^2 ≤
      4 * (N*S.𝔤.Cadj*(N*A.cT-s^2*(x ⬝ᵥ x))) :=
  (negative_test Q g h₀ h₂ hd hs _).trans
    (mul_le_mul_of_nonneg_left (negative_energy h hb hp hh hi) (by norm_num))

end Casimir

end Kpz.ThermalRegister
