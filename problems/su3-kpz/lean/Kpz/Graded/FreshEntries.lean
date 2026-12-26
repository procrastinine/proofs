import Kpz.Graded.Occupation

/-!
# Partial trace of a site matrix unit

The signs of the register can be placed on the left of each entry of
the gate, or on the right for its adjoint. In the partial trace these
signs either cancel or act by unitaries on the two sides of the result.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.LaxFamily
open scoped ComplexConjugate Kronecker

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ)

def offset (s : ℕ) (u : ℝ) : ℂ := u - Complex.I * ((s - 1 : ℂ) / 2)

def letter (x : ℂ) (f : Fin d → Fin d → ℂ) (a b : Fin d) :=
  (if a = b then x • (1 : Matrix (Sec odd s) (Sec odd s) ℂ) else 0) +
    f a b • (reg odd s).e a b

def incoming (a _b : Fin d) := Complex.I * sg odd a a

def outgoing (_a b : Fin d) := -Complex.I * sg odd b b

lemma ent_incoming (u : ℝ) (a b : Fin d) :
    ent (gate odd s u).R b a = nc s u • ((reg odd s).par a *
      letter odd s (offset s u) (incoming odd) a b) := by
  rw [ent_gate, letter, mul_add, mul_smul_comm, (reg odd s).par_e, Rep.exch, Rep.twist,
    smul_smul, smul_smul, incoming,
    show Complex.I * sg odd a a * (sg odd a a * sg odd a b) = Complex.I * sg odd a b by
      rw [mul_assoc, ← mul_assoc (sg odd a a), sg_sq, one_mul]]
  by_cases h : a = b
  · subst b; simp [offset]
  · simp [h, Ne.symm h]

lemma ent_outgoing (u : ℝ) (a b : Fin d) :
    ent ((gate odd s u).R)ᴴ b a = nc s u • (letter odd s (star (offset s u)) (outgoing odd) a b *
      (reg odd s).par b) := by
  rw [ent_conjTranspose, ent_gate, conjTranspose_smul, nc_star, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, Rep.exch, conjTranspose_smul, sg_star, conjTranspose_mul, reg_par_star,
    reg_star, (reg odd s).par_e, smul_smul (sg odd b a),
    ← mul_assoc (sg odd b a), sg_sq, one_mul, letter, add_mul, smul_mul_assoc,
    smul_smul, outgoing, show star Complex.I = -Complex.I from Complex.conj_I, Rep.twist]
  by_cases h : a = b
  · subst b; simp [reg_par_star, offset]
  · simp [h, Ne.symm h]

def residual (z e : ℂ) (b c : Fin d) :=
  (z + e * ((s + d : ℂ) - sg odd c c)) • (reg odd s).e b c -
    (e * 2) • ((reg odd s).e b c * total odd s (oddP odd))

private lemma letter_prod (x : ℂ) (f : Fin d → Fin d → ℂ) (b c a : Fin d)
    {e : ℂ} (he : star (f a b) * f a c = e) :
    (letter odd s x f a b)ᴴ * letter odd s x f a c =
      (if a = b then (if b = c then (star x * x) • 1 else 0) +
        (star x * f b c) • (reg odd s).e b c else 0) +
      (if a = c then (star (f c b) * x) • (reg odd s).e b c else 0) +
      e • ((reg odd s).e b a * (reg odd s).e a c) := by
  unfold letter
  by_cases hab : a = b <;> by_cases hac : a = c
  · subst b c
    simp only [ite_true, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
      reg_star, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, he]
    abel
  · subst b
    simp only [ite_true, ite_eq_right hac, zero_add, add_zero, conjTranspose_one, one_mul, conjTranspose_add, conjTranspose_smul, reg_star, add_mul, smul_mul_smul_comm, he]
  · subst c
    simp only [ite_true, ite_eq_right hab, zero_add, mul_one, conjTranspose_smul, reg_star, mul_add, smul_mul_smul_comm, he]
  · simp only [ite_eq_right hab, ite_eq_right hac, zero_add, conjTranspose_smul, reg_star, smul_mul_smul_comm, he]

lemma letter_sum (x : ℂ) (f : Fin d → Fin d → ℂ) (b c : Fin d)
    {e : ℂ} (he : ∀ a, star (f a b) * f a c = e) :
    ∑ a, (letter odd s x f a b)ᴴ * letter odd s x f a c =
      (if b = c then (star x * x) • 1 else 0) +
        residual odd s (star x * f b c + star (f c b) * x) e b c := by
  rw [sum_congr rfl (fun a _ => letter_prod odd s x f b c a (he a)), sum_add_distrib, sum_add_distrib,
    ← smul_sum, reg_product_sum, residual]
  simp only [sum_ite_eq', mem_univ, ite_true, smul_sub, smul_smul, add_smul]
  abel

end Kpz.Graded
