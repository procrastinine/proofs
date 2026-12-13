module

public import Kpz.Profile.WaveSquareLead

/-!
# Separating the matrix entries in the Ward identity

It suffices to test coordinate projections and projections onto
two-coordinate lines with relative phases one and i.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {n : ℕ}

def unitEntry (i j : Fin n) : Line.M n := single i j 1

def direction (i j : Fin n) (u : ℂ) : Line.M n :=
  (1/2:ℂ) • ((unitEntry i i + unitEntry j j) +
    (u • unitEntry i j + conj u • unitEntry j i))

lemma direction_self (i j : Fin n) (u : ℂ) : (direction i j u).IsHermitian := by
  rw [IsHermitian,direction]
  simp only [conjTranspose_smul,conjTranspose_add,unitEntry,conjTranspose_single,star_one,
    starRingEnd_apply,star_star,star_div₀,star_ofNat]
  rw [add_comm (star u • _)]

lemma direction_square {i j : Fin n} (h : i ≠ j) {u : ℂ} (hu : conj u * u = 1) :
    direction i j u * direction i j u = direction i j u := by
  have hv : u * conj u = 1 := (mul_comm _ _).trans hu
  rw [direction,smul_mul_assoc,mul_smul_comm]
  simp only [mul_smul_comm,smul_mul_assoc,unitEntry,add_mul,mul_add,
    Matrix.single_mul_single_same,Matrix.single_mul_single_of_ne _ _ _ _ h,
    Matrix.single_mul_single_of_ne _ _ _ _ h.symm,mul_one,
    smul_zero,add_zero,zero_add]
  simp only [smul_add,smul_smul,hu,hv,one_smul]
  module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem separate (F : Line.M n →ₗ[ℂ] V)
    (h : ∀ P : Line.M n, P.IsHermitian → P*P = P → F P = 0) (i j : Fin n) :
    F (unitEntry i j) = 0 := by
  have diag (k : Fin n) : F (unitEntry k k) = 0 :=
    h _ (by simp [IsHermitian,unitEntry]) (by simp [unitEntry])
  by_cases he : i = j
  · exact he ▸ diag j
  have hs (u : ℂ) (hu : conj u * u = 1) :
      u • F (unitEntry i j) + conj u • F (unitEntry j i) = 0 := by
    have hm := h _ (direction_self i j u) (direction_square he hu)
    rw [direction,map_smul,map_add,map_add,diag,diag,add_zero,zero_add,map_add,map_smul,map_smul]
      at hm
    exact (smul_eq_zero.mp hm).resolve_left (by norm_num)
  have h₁ := hs 1 (by simp)
  have h₂ := hs Complex.I (by simp)
  simp only [map_one,one_smul] at h₁
  rw [Complex.conj_I,neg_smul,← sub_eq_add_neg,← smul_sub] at h₂
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp h₂).resolve_left Complex.I_ne_zero)
  rw [← heq,← two_smul ℂ] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left (by norm_num)

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
