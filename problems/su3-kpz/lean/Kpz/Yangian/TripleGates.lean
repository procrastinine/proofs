import Kpz.Yangian.Exchanges
import Kpz.LaxFamily.WedgeInterchange
import Kpz.LaxFamily.WedgeSutherland

/-!
# Embedding pair gates into the three-site problem

This section allows unequal dimensions on the three sites. Each pair
gate satisfies its own two-site equation. The identities below imply
that the two products reversing the sites have the same action on the
ordered generators.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

def leg₁ (A : Rep G ι) (a : Fin N) : TripleM ι κ ρ := A.T a ⊗ₖ 1
def leg₂ (B : Rep G κ) (a : Fin N) : TripleM ι κ ρ := 1 ⊗ₖ (B.T a ⊗ₖ 1)
def leg₃ (C : Rep G ρ) (a : Fin N) : TripleM ι κ ρ := 1 ⊗ₖ (1 ⊗ₖ C.T a)

variable (A : Rep G ι) (B : Rep G κ) (C : Rep G ρ)

lemma lift₁₂_left (a : Fin N) :
    emb12Hom ι κ ρ (siteL A a) = leg₁ A a := by
  rw [emb12Hom_apply, siteL, emb12_aux_eq, leg₁]

lemma lift₁₂_right (a : Fin N) :
    emb12Hom ι κ ρ (siteR B a) = leg₂ B a := by
  rw [emb12Hom_apply]
  change emb12 (siteHom ι κ (B.T a)) = _
  rw [← emb23_auxHom, emb23_eq, auxHom_apply, leg₂]

lemma lift₁₃_left (a : Fin N) :
    emb13Hom ι κ ρ (siteL A a) = leg₁ A a := by
  rw [emb13Hom_apply]
  change emb13 (auxHom ι ρ (A.T a)) = _
  rw [emb13_auxHom, auxHom_apply, emb12_aux_eq, leg₁]

lemma lift₁₃_right (a : Fin N) :
    emb13Hom ι κ ρ (siteR C a) = leg₃ C a := by
  rw [emb13Hom_apply]
  change emb13 (siteHom ι ρ (C.T a)) = _
  rw [emb13_siteHom, emb23_eq, siteHom_apply, leg₃]

lemma lift₂₃_left (a : Fin N) :
    emb23Hom ι κ ρ (siteL B a) = leg₂ B a := by
  rw [emb23Hom_apply, emb23_eq, siteL, leg₂]

lemma lift₂₃_right (a : Fin N) :
    emb23Hom ι κ ρ (siteR C a) = leg₃ C a := by
  rw [emb23Hom_apply, emb23_eq, siteR, leg₃]

lemma spectator₁₂ (M : PairM ι κ) (a : Fin N) :
    Commute (emb12Hom ι κ ρ M) (leg₃ C a) := by
  rw [emb12Hom_apply, ← lift₂₃_right, emb23Hom_apply]
  exact emb12_comm_site M (C.T a)

lemma spectator₂₃ (M : PairM κ ρ) (a : Fin N) :
    Commute (emb23Hom ι κ ρ M) (leg₁ A a) := by
  rw [emb23Hom_apply, emb23_eq, leg₁]
  show _ * _ = _ * _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

lemma spectator₁₃ (M : PairM ι ρ) (a : Fin N) :
    Commute (emb13Hom ι κ ρ M) (leg₂ B a) := by
  rw [emb13Hom_apply, ← lift₂₃_left, emb23Hom_apply]
  show _ * _ = _ * _
  ext ⟨i,j,k⟩ ⟨i',j',k'⟩
  simp only [siteL, Matrix.mul_apply, Fintype.sum_prod_type, emb13_apply, emb23_apply,
    kronecker_apply, Matrix.one_apply, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

lemma flip₂₁ (a : Fin N) :
    twist G (leg₂ (ρ := ρ) B) (leg₁ A) a = -twist G (leg₁ A) (leg₂ B) a := by
  apply twist_flip
  intro b c
  simp only [leg₁, leg₂, ← mul_kronecker_mul, one_mul, mul_one]

lemma flip₃₁ (a : Fin N) :
    twist G (leg₃ (κ := κ) C) (leg₁ A) a = -twist G (leg₁ A) (leg₃ C) a := by
  apply twist_flip
  intro b c
  simp only [leg₁, leg₃, ← mul_kronecker_mul, one_mul, mul_one]

lemma flip₃₂ (a : Fin N) :
    twist G (leg₃ (ι := ι) C) (leg₂ B) a = -twist G (leg₂ B) (leg₃ C) a := by
  apply twist_flip
  intro b c
  simp only [leg₂, leg₃, ← mul_kronecker_mul, one_mul, mul_one]

/-- Rapidity-weighted linear spin. -/
def spinLinear (u v w : ℝ) (a : Fin N) : TripleM ι κ ρ :=
  (u : ℂ) • leg₁ A a + (v : ℂ) • leg₂ B a + (w : ℂ) • leg₃ C a

/-- Sum of ordered two-site terms, in the order 123. -/
def spinTwist (a : Fin N) : TripleM ι κ ρ :=
  twist G (leg₁ A) (leg₂ B) a + twist G (leg₁ A) (leg₃ C) a + twist G (leg₂ B) (leg₃ C) a

theorem spinLinear_shift (u v w t : ℝ) (a : Fin N) :
    spinLinear A B C u (v+t) (w+2*t) a =
      spinLinear A B C u v w a + (t : ℂ) • spinSlope B C a := by
  simp only [spinLinear, spinSlope, leg₂, leg₃, weighted, kronecker_add, kronecker_smul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  module

variable {A B C} {L : PairM ι κ} {R : PairM ι ρ} {T : PairM κ ρ}

def braidDiff (L : PairM ι κ) (R : PairM ι ρ) (T : PairM κ ρ) : TripleM ι κ ρ :=
  emb12 L * emb13 R * emb23 T - emb23 T * emb13 R * emb12 L

/-- Both ordered products intertwine the initial and reversed orderings. -/
theorem braid_intertwine {u v w : ℝ}
    (h₁₂ : GateAt A B (u-v) L) (h₁₃ : GateAt A C (u-w) R) (h₂₃ : GateAt B C (v-w) T)
    (a : Fin N) :
    adM (spinTotal A B C a) (braidDiff L R T) = 0 ∧
    braidDiff L R T * (spinLinear A B C u v w a + spinTwist A B C a) =
      (spinLinear A B C u v w a - spinTwist A B C a) * braidDiff L R T := by
  have hl := h₁₂.lift (emb12Hom ι κ ρ) (lift₁₂_left A) (lift₁₂_right B)
    (spectator₁₂ C L) w a
  have hr := h₁₃.lift (emb13Hom ι κ ρ) (lift₁₃_left A) (lift₁₃_right C)
    (spectator₁₃ B R) v a
  have ht := h₂₃.lift (emb23Hom ι κ ρ) (lift₂₃_left B) (lift₂₃_right C)
    (spectator₂₃ A T) u a
  rw [add_right_comm, add_right_comm ((u : ℂ) • _), flip₃₂, ← sub_eq_add_neg] at hr
  rw [add_comm (_ + _) (leg₁ A a), ← add_assoc,
    add_comm (_ + _) ((u : ℂ) • _), ← add_assoc, flip₂₁, flip₃₁, ← neg_add] at ht
  exact reverse_difference hl hr ⟨ht.total, ht.here, by simpa only [neg_neg, emb23Hom_apply] using ht.other.neg_right⟩

end Kpz.Yangian
