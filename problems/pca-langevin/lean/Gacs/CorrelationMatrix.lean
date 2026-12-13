import Gacs.CorrelationGram

/-!
# From marginal eigenbases to the correlation matrix

The normalized row bases are constructed from the entries of a
purification in product bases which diagonalize the two marginals.
The operator Schmidt rank is the ordinary rank after rearranging
the four indices.
-/

noncomputable section
namespace Gacs.Correlation

open Matrix Finset
open scoped ComplexConjugate

variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]
  [DecidableEq I] [DecidableEq J]

def regroup (M : Matrix (I × J) (I × J) ℂ) : Matrix (I × I) (J × J) ℂ :=
  Matrix.of fun x y => M (x.1,y.1) (x.2,y.2)

def rescale (M : Matrix (I × J) (I × J) ℂ) (a : I → ℝ) (b : J → ℝ) :
    Matrix (I × I) (J × J) ℂ :=
  Matrix.of fun x y => ↑(a x.1) * regroup M x y * ↑(b y.2)

theorem rescale_rank (M : Matrix (I × J) (I × J) ℂ) (a : I → ℝ) (b : J → ℝ) :
    (rescale M a b).rank ≤ (regroup M).rank := by
  let L := diagonal fun x : I × I => (a x.1 : ℂ)
  let R := diagonal fun y : J × J => (b y.2 : ℂ)
  have he : rescale M a b = L * regroup M * R := by
    ext x y
    rw [show R = diagonal (fun y : J × J => (b y.2 : ℂ)) from rfl,mul_diagonal,
      show L = diagonal (fun x : I × I => (a x.1 : ℂ)) from rfl,diagonal_mul]
    rfl
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

def invRoot (x : ℝ) := (Real.sqrt x)⁻¹

theorem root_identity {x : ℝ} (hx : 0 < x) : invRoot x * invRoot x * x = 1 := by
  rw [invRoot,← mul_inv,← pow_two,Real.sq_sqrt hx.le,inv_mul_cancel₀ hx.ne']

def HasWeights (f : I → J → ℂ) (a : I → ℝ) :=
  ∀ i k, ∑ j, f i j * conj (f k j) = if i = k then (a i : ℂ) else 0

def normalize (a : I → ℝ) (f : I → J → ℂ) (i : I) (j : J) :=
  (invRoot (a i) : ℂ)*f i j

omit [DecidableEq J] [Fintype I] in
theorem HasWeights.normal {a : I → ℝ} {f : I → J → ℂ}
    (hf : HasWeights f a) (ha : ∀ i, 0 < a i) :
    OrthogonalRows (normalize a f) := by
  intro i k
  calc
    _ = (invRoot (a i) : ℂ) * ↑(invRoot (a k)) * ∑ j, f i j * conj (f k j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [normalize,normalize,map_mul,Complex.conj_ofReal]
      ring
    _ = _ := by
      rw [hf i k]
      by_cases h : i = k
      · subst k
        simp only [ite_true,← Complex.ofReal_mul,root_identity (ha i),Complex.ofReal_one]
      · simp [h]

def rows (A : Matrix (I × J) E ℂ) (i : I) (v : J × E) := A (i,v.1) v.2

def cols (A : Matrix (I × J) E ℂ) (j : J) (v : I × E) := conj (A (v.1,j) v.2)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem normalized_link (A : Matrix (I × J) E ℂ) (a : I → ℝ) (b : J → ℝ) :
    link (normalize a (rows A)) (normalize b (cols A)) =
      rescale (A*Aᴴ) (invRoot ∘ a) (invRoot ∘ b) := by
  ext x y
  simp only [link,Matrix.of_apply,normalize,rows,cols,rescale,regroup,Matrix.mul_apply,
    conjTranspose_apply,Complex.star_def,Function.comp_apply,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem normalized_square (A : Matrix (I × J) E ℂ) {a : I → ℝ} {b : J → ℝ}
    (hl : HasWeights (rows A) a) (hr : HasWeights (cols A) b)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    hs (rescale (A*Aᴴ) (invRoot ∘ a) (invRoot ∘ b)) ≤ (regroup (A*Aᴴ)).rank := by
  have ht := link_rank (hl.normal ha) (hr.normal hb)
  rw [normalized_link] at ht
  exact ht.trans (Nat.cast_le.mpr (rescale_rank _ _ _))

end Gacs.Correlation
