import Kpz.Yangian.TripleGates

/-!
# Pair exchanges with a nonzero level-one action

An auxiliary spin may have several irreducible summands. Along with the spin
`T`, its contribution to the level-one generator contains an operator `J`.
In a reversal of three sites this extra term is unchanged by the swap of
the physical spins, so the same two paths give intertwiners.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.AuxiliarySpin

variable {N : ℕ} {G : LieAlg N}
  {ι κ ρ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

def first (T : Fin N → Mat ι) (a : Fin N) : PairM ι κ := T a ⊗ₖ 1

variable (T J : Fin N → Mat ι) (B : Rep G κ) (C : Rep G ρ)

structure Exchange (u v : ℝ) (M : PairM ι κ) : Prop where
  spin : ∀ a, Commute M (first T a + siteR B a)
  order : ∀ a, M * ((u : ℂ) • first T a + (v : ℂ) • siteR B a + first J a +
      twist G (first T) (siteR B) a) =
    ((u : ℂ) • first T a + (v : ℂ) • siteR B a + first J a -
      twist G (first T) (siteR B) a) * M

def total (a : Fin N) : TripleM ι κ ρ := first T a + leg₂ B a + leg₃ C a

def linear (u v w : ℝ) (a : Fin N) : TripleM ι κ ρ :=
  (u : ℂ) • first T a + (v : ℂ) • leg₂ B a + (w : ℂ) • leg₃ C a + first J a

def turns (a : Fin N) : TripleM ι κ ρ :=
  twist G (first T) (leg₂ B) a + twist G (first T) (leg₃ C) a + twist G (leg₂ B) (leg₃ C) a

omit [Fintype ι] in
lemma linear_shift (u v w t : ℝ) (a : Fin N) :
    linear T J B C u (v+t) (w+2*t) a =
      linear T J B C u v w a + (t : ℂ) • spinSlope B C a := by
  simp only [linear, spinSlope, leg₂, leg₃, weighted, kronecker_add, kronecker_smul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  module

lemma lift₁₂ (a : Fin N) :
    emb12Hom ι κ ρ (first T a) = first T a := by
  rw [emb12Hom_apply, first, emb12_aux_eq, first]

lemma lift₁₃ (a : Fin N) :
    emb13Hom ι κ ρ (first T a) = first T a := by
  rw [emb13Hom_apply]
  change emb13 (auxHom ι ρ (T a)) = _
  rw [emb13_auxHom, auxHom_apply, emb12_aux_eq, first]

lemma outside (M : PairM κ ρ) (a : Fin N) :
    Commute (emb23Hom ι κ ρ M) (first T a) := by
  rw [emb23Hom_apply, emb23_eq, first]
  show _ * _ = _ * _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

lemma flip₂ (a : Fin N) :
    twist G (leg₂ (ρ := ρ) B) (first T) a = -twist G (first T) (leg₂ B) a := by
  apply twist_flip
  intro b c
  simp only [first, leg₂, ← mul_kronecker_mul, one_mul, mul_one]

lemma flip₃ (a : Fin N) :
    twist G (leg₃ (κ := κ) C) (first T) a = -twist G (first T) (leg₃ C) a := by
  apply twist_flip
  intro b c
  simp only [first, leg₃, ← mul_kronecker_mul, one_mul, mul_one]

variable {T J B C} {u v w : ℝ} {L : PairM ι κ} {R : PairM ι ρ} {M : PairM κ ρ}

lemma Exchange.lift (h : Exchange T J B u v L) (φ : PairM ι κ →ₐ[ℂ] Mat ρ)
    {U V W D : Fin N → Mat ρ} (hL : ∀ b, φ (first T b) = U b)
    (hJ : ∀ b, φ (first J b) = D b)
    (hR : ∀ b, φ (siteR B b) = V b) (hW : ∀ b, Commute (φ L) (W b))
    (w : ℝ) (a : Fin N) :
    Step (φ L) (U a + V a + W a) ((u : ℂ) • U a + (v : ℂ) • V a + (w : ℂ) • W a + D a)
      (twist G U V a) (twist G U W a + twist G V W a) := by
  have hp (b : Fin N) : Commute (φ L) (U b + V b) := by
    change φ L * _ = _ * φ L
    simpa only [map_mul, map_add, hL, hR] using congrArg φ (h.spin b).eq
  refine ⟨(hp a).add_right (hW a), ?_, commute_twist_sum hp hW a⟩
  have he := congrArg φ (h.order a)
  simp only [map_mul, map_add, map_sub, map_smul, twist_map, hL, hR, hJ] at he
  rw [add_right_comm _ ((w : ℂ) • W a) (D a), add_right_comm, mul_add, he,
    mul_smul_comm, (hW a).eq, ← smul_mul_assoc, ← add_mul]
  congr 1
  abel

theorem intertwine (h₁₂ : Exchange T J B u v L) (h₁₃ : Exchange T J C u w R)
    (h₂₃ : GateAt B C (v-w) M) (a : Fin N) :
    adM (total T B C a) (braidDiff L R M) = 0 ∧
    braidDiff L R M * (linear T J B C u v w a + turns T B C a) =
      (linear T J B C u v w a - turns T B C a) * braidDiff L R M := by
  have hl := h₁₂.lift (emb12Hom ι κ ρ) (lift₁₂ T) (lift₁₂ J) (lift₁₂_right B)
    (spectator₁₂ C L) w a
  have hr := h₁₃.lift (emb13Hom ι κ ρ) (lift₁₃ T) (lift₁₃ J) (lift₁₃_right C)
    (spectator₁₃ B R) v a
  have ht := h₂₃.lift (emb23Hom ι κ ρ) (lift₂₃_left B) (lift₂₃_right C)
    (outside T M) u a
  rw [add_right_comm, add_right_comm ((u : ℂ) • _), flip₃₂, ← sub_eq_add_neg] at hr
  rw [add_comm (_ + _) (first T a), ← add_assoc,
    add_comm (_ + _) ((u : ℂ) • _), ← add_assoc, flip₂, flip₃, ← neg_add] at ht
  apply reverse_difference hl hr
  refine ⟨ht.total, ?_, by simpa only [neg_neg, emb23Hom_apply] using ht.other.neg_right⟩
  rw [← emb23Hom_apply, add_right_comm, mul_add, ht.here, (outside J M a).eq, ← add_mul]
  congr 1
  abel

end Kpz.Yangian.AuxiliarySpin

