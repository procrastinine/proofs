import Kpz.Yangian.SitePairing
import Kpz.Yangian.WordReduction

/-!
# A weighted commutator identity in a root basis

Use positive root vectors Eᵢ with Fᵢ = Eᵢᴴ and real structure
constants. Only off-diagonal mixed brackets are needed, since
the determinant of two root weights vanishes on the diagonal.
For each root triple, the determinant takes the same value on
(i,j), (i,k) and (k,j) when k is the sum of i and j.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {d : ℕ} {J : Type*} [Fintype J]

/-- The positive and mixed root brackets in a normalized basis.
The coefficient of the Cartan term in a diagonal mixed bracket
is immaterial. -/
structure RootBrackets (d : ℕ) (J : Type*) [Fintype J] where
  E : J → One d
  N : J → J → J → ℝ
  anti : ∀ i j k, N i j k = -N j i k
  raise : ∀ i j, adM (E i) (E j) = ∑ k, (N i j k : ℂ) • E k
  mixed : ∀ i j, i ≠ j → adM (E i)ᴴ (E j) =
    ∑ k, ((N i k j : ℂ) • E k + (N j k i : ℂ) • (E k)ᴴ)

namespace RootBrackets

variable (R : RootBrackets d J)

def F (i : J) := (R.E i)ᴴ

def block (i : J) : One d := R.F i * R.E i

def step (i : J) : Two d := R.E i ⊗ₖ R.F i

def Weight (u : J → ℝ) : Prop :=
  ∀ i j k, R.N i j k ≠ 0 → u k = u i + u j

def det (u v : J → ℝ) (i j : J) : ℂ := (u i : ℂ) * v j - (v i : ℂ) * u j

def coeff (u v : J → ℝ) (i j k : J) : ℂ := det u v i j * R.N i j k

lemma lower (i j : J) :
    adM (R.F i) (R.F j) = -∑ k, (R.N i j k : ℂ) • R.F k := by
  have he := congrArg Matrix.conjTranspose (R.raise j i)
  simp only [ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_neg, conjTranspose_sum,
    conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, R.anti j i, Complex.ofReal_neg,
    neg_smul, Finset.sum_neg_distrib] at he
  exact he

omit [Fintype J] in
lemma det_diag (u v : J → ℝ) (i : J) : det u v i i = 0 := by rw [det, mul_comm, sub_self]

omit [Fintype J] in
lemma det_star (u v : J → ℝ) (i j : J) : star (det u v i j) = det u v i j := by
  simp [det]

lemma coeff_star (u v : J → ℝ) (i j k : J) :
    star (R.coeff u v i j k) = R.coeff u v i j k := by
  rw [coeff, star_mul', det_star, Complex.star_def, Complex.conj_ofReal]

variable {R} {u v : J → ℝ} (hu : R.Weight u) (hv : R.Weight v)

include hu hv

lemma mixed_positive (i j k : J) :
    det u v i k * (R.N i j k : ℂ) = R.coeff u v i j k := by
  by_cases he : R.N i j k = 0
  · simp [coeff, he]
  rw [coeff, det, det, hu i j k he, hv i j k he, Complex.ofReal_add, Complex.ofReal_add]
  ring

lemma mixed_negative (i j k : J) :
    det u v k j * (R.N j i k : ℂ) = -R.coeff u v i j k := by
  rw [R.anti j i, Complex.ofReal_neg]
  by_cases he : R.N i j k = 0
  · simp [coeff, he]
  rw [coeff, det, det, hu i j k he, hv i j k he, Complex.ofReal_add, Complex.ofReal_add]
  ring

omit hu hv

lemma block_ad (i j : J) (hij : i ≠ j) :
    adM (R.block i) (R.E j) =
    ∑ k, ((R.N i j k : ℂ) • (R.F i * R.E k) +
      (R.N i k j : ℂ) • (R.E k * R.E i) + (R.N j k i : ℂ) • (R.F k * R.E i)) := by
  have hm : adM (R.F i) (R.E j) =
      ∑ k, ((R.N i k j : ℂ) • R.E k + (R.N j k i : ℂ) • R.F k) := R.mixed i j hij
  have h : adM (R.block i) (R.E j) =
      R.F i * adM (R.E i) (R.E j) + adM (R.F i) (R.E j) * R.E i := by
    rw [block, ad_apply, ad_apply, ad_apply]
    noncomm_ring
  rw [h, R.raise, hm]
  simp only [Finset.mul_sum, Finset.sum_mul, add_mul, smul_mul_assoc, mul_smul_comm,
    Finset.sum_add_distrib, add_assoc]

lemma weighted_block (u v : J → ℝ) (i j : J) :
    det u v i j • (adM (R.block i) (R.E j) ⊗ₖ R.F j) =
    ∑ k, (R.coeff u v i j k • ((R.F i * R.E k) ⊗ₖ R.F j) +
      (det u v i j * (R.N i k j : ℂ)) • ((R.E k * R.E i) ⊗ₖ R.F j) +
      (det u v i j * (R.N j k i : ℂ)) • ((R.F k * R.E i) ⊗ₖ R.F j)) := by
  by_cases hij : i = j
  · subst j
    simp [coeff, det_diag]
  rw [R.block_ad i j hij]
  simp only [sum_kron, Finset.smul_sum, add_kronecker, smul_kronecker, smul_add,
    smul_smul, coeff]

variable (R u v)

def remainder : Two d :=
  ∑ i, ∑ j, ∑ k, R.coeff u v i j k • ((R.E j * R.E i) ⊗ₖ R.F k)

variable {R u v}

include hu hv

lemma collapse :
    ∑ i, ∑ j, det u v i j • (adM (R.block i) (R.E j) ⊗ₖ R.F j) =
      R.remainder u v := by
  let P := fun i j k => R.coeff u v i j k • ((R.F i * R.E k) ⊗ₖ R.F j)
  let L := fun i j k => R.coeff u v i j k • ((R.E j * R.E i) ⊗ₖ R.F k)
  have he (i j : J) : det u v i j • (adM (R.block i) (R.E j) ⊗ₖ R.F j) =
      ∑ k, (P i j k + L i k j - P k j i) := by
    rw [R.weighted_block]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [P, L, mixed_positive hu hv i k j, mixed_negative hu hv k j i, neg_smul,
      sub_eq_add_neg]
  have hP : (∑ i, ∑ j, ∑ k, P k j i) = ∑ i, ∑ j, ∑ k, P i j k := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hL : (∑ i, ∑ j, ∑ k, L i k j) = ∑ i, ∑ j, ∑ k, L i j k :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, hP, hL, add_sub_cancel_left]
  rfl

end RootBrackets

end Kpz.Yangian
