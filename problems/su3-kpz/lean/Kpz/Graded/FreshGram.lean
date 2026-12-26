import Kpz.Graded.FreshEntries

/-!
# The fresh register on matrix units

The diagonal term of the partial trace is independent of the colour
and therefore cancels on a traceless site input.
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.LaxFamily
open scoped ComplexConjugate Kronecker

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ)

def gram {α : Type} [Fintype α] (U : Matrix (α × Fin d) (α × Fin d) ℂ) (b c : Fin d) :=
  ∑ a, (ent U b a)ᴴ * ent U c a

def linearPart (x : ℂ) (f : Fin d → Fin d → ℂ) (b c : Fin d) :=
  star x * f b c + star (f c b) * x

lemma in_gram (u : ℝ) (b c : Fin d) :
    gram (gate odd s u).R b c =
      (((wt s u)⁻¹ : ℝ) : ℂ) •
        ((if b = c then (star (offset s u) * offset s u) • 1 else 0) +
          residual odd s (linearPart (offset s u) (incoming odd) b c) 1 b c) := by
  have h (a : Fin d) : star (incoming odd a b) * incoming odd a c = 1 := by
    rw [incoming, incoming, star_mul', sg_star, show star Complex.I = -Complex.I from Complex.conj_I]
    rw [mul_mul_mul_comm, sg_sq, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [gram, linearPart, ← letter_sum odd s _ _ _ _ h, Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [ent_incoming, ent_incoming, conjTranspose_smul, nc_star, conjTranspose_mul,
    reg_par_star, smul_mul_smul_comm, nc_sq, mul_assoc, ← mul_assoc (reg odd s |>.par a),
    (reg odd s).par_sq, one_mul]

lemma out_gram (u : ℝ) (b c : Fin d) :
    gram (gate odd s u).Rᴴ b c =
      (((wt s u)⁻¹ : ℝ) : ℂ) •
        ((if b = c then (offset s u * star (offset s u)) • 1 else 0) +
          (reg odd s).par b * residual odd s (linearPart (star (offset s u)) (outgoing odd) b c)
            (sg odd b b * sg odd c c) b c * (reg odd s).par c) := by
  have h (a : Fin d) : star (outgoing odd a b) * outgoing odd a c = sg odd b b * sg odd c c := by
    rw [outgoing, outgoing, star_mul', sg_star, star_neg, show star Complex.I = -Complex.I from Complex.conj_I]
    rw [mul_mul_mul_comm, neg_neg, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hp : (reg odd s).par b *
      (if b = c then (star (star (offset s u)) * star (offset s u)) • 1 else 0) * (reg odd s).par c =
      (if b = c then (offset s u * star (offset s u)) • 1 else 0) := by
    by_cases he : b = c
    · subst c; rw [ite_eq_left rfl, ite_eq_left rfl, star_star, mul_smul_comm,
        mul_one, smul_mul_assoc, (reg odd s).par_sq]
    · simp [he]
  rw [gram, ← hp, ← add_mul, ← mul_add, linearPart, ← letter_sum odd s _ _ _ _ h,
    Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [ent_outgoing, ent_outgoing, conjTranspose_smul, nc_star, conjTranspose_mul,
    reg_par_star, smul_mul_smul_comm, nc_sq]
  simp only [mul_assoc]

lemma site_gram {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix (Fin d) (Fin d) ℂ) :
    trR (Uᴴ * ((1 : Matrix α α ℂ) ⊗ₖ Y) * U) =
      (d : ℂ)⁻¹ • ∑ b, ∑ c, Y b c • gram U b c := by
  change ptrS (Uᴴ * siteHom α (Fin d) Y * U) = _
  rw [ptrS_eq_sum, Fintype.card_fin, mul_assoc]
  simp only [ent_mul, ent_site, ent_conjTranspose, Finset.mul_sum,
    smul_mul_assoc, one_mul, mul_smul_comm, gram, Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

lemma traceless_gram {α : Type} [Fintype α] [DecidableEq α] {z w : ℂ}
    {U : Matrix (α × Fin d) (α × Fin d) ℂ} {Y : Matrix (Fin d) (Fin d) ℂ} (hY : trace Y = 0)
    (Z : Fin d → Fin d → Matrix α α ℂ)
    (h : ∀ b c, gram U b c = w • ((if b = c then z • 1 else 0) + Z b c)) :
    trR (Uᴴ * ((1 : Matrix α α ℂ) ⊗ₖ Y) * U) =
      (d : ℂ)⁻¹ • w • ∑ b, ∑ c, Y b c • Z b c := by
  rw [site_gram]
  simp only [h, smul_comm (Y _ _) w, ← smul_sum, smul_add, sum_add_distrib]
  have he : (∑ b, ∑ c, Y b c • (if b = c then z • (1 : Matrix α α ℂ) else 0)) = 0 := by
    simp only [smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true, ← Finset.sum_smul]
    change trace Y • _ = _
    rw [hY, zero_smul]
  rw [he, smul_zero, smul_zero, zero_add]

end Kpz.Graded
