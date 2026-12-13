module

public import Mbl.Heisenberg.Preparation.Separation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing

/-!
# A contraction for separated spectral subspaces
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

namespace Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Mat ι} {e : ι → ℝ} {s t : Finset ι} {δ r : ℝ}

/-- Size required of a perturbation, relative to a gap δ, to continue a
spectral projection in the ball of radius r about its original value. -/
structure Small (A : Mat ι) (δ r : ℝ) : Prop where
  gap : 0 < δ
  radius : 0 ≤ r
  half : r ≤ 1/2
  scaled : dim ι * r ≤ 1/8
  norm : 4 * dim ι * ‖A‖ ≤ δ * r

/-- We solve for the correction X to the diagonal projection P. Inside
each diagonal block use (P+X)²=P+X. Between blocks use the commutator
with diag(e)+A. Only the latter entries involve division. -/
def step (e : ι → ℝ) (s : Finset ι) (A X : Mat ι) : Mat ι :=
  Matrix.of fun i j =>
    if i ∈ s ↔ j ∈ s then
      if i ∈ s then -(X*X) i j else (X*X) i j
    else (((select s + X) * A - A * (select s + X)) i j) / ((e i:ℂ) - (e j:ℂ))

variable {X Y : Mat ι}

lemma step_fix (h : Separated e s δ) (hd : 0 < δ)
    (hp : (select s + X) * (select s + X) = select s + X)
    (hc : Commute (select s + X) (realDiag e + A)) : step e s A X = X := by
  have hh : select s * X + X * select s + X * X = X := by
    rw [add_mul,mul_add,mul_add,select_mul_self] at hp
    linear_combination (norm := abel) hp
  have he : (select s + X) * A - A * (select s + X) = realDiag e * X - X * realDiag e := by
    have h₁ := hc.eq
    rw [mul_add (select s+X),add_mul (realDiag e),add_mul _ _ (realDiag e),
      mul_add (realDiag e),(select_diag s e).eq] at h₁
    linear_combination (norm := abel) h₁
  ext i j
  rw [step,Matrix.of_apply]
  split
  · rename_i hij
    have hi := congrArg (fun Z : Mat ι => Z i j) hh
    simp only [Matrix.add_apply,select,diagonal_mul,mul_diagonal] at hi
    by_cases h' : i ∈ s
    · simp only [h',hij.mp h',↓reduceIte,one_mul,mul_one] at hi ⊢
      linear_combination (norm := abel) -hi
    · simpa only [h',mt hij.mpr h',↓reduceIte,zero_mul,mul_zero,zero_add] using hi
  · rename_i hij
    have hz : (e i:ℂ) - (e j:ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub,ne_eq,Complex.ofReal_eq_zero]
      exact abs_pos.mp (hd.trans_le (h.cross i j hij))
    rw [he,Matrix.sub_apply,realDiag,diagonal_mul,mul_diagonal,div_eq_iff hz]
    ring

lemma step_comm_le (A X : Mat ι) :
    ‖X * A - A * X‖ ≤ 2 * ‖A‖ * ‖X‖ := by
  refine (norm_sub_le _ _).trans (le_trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) ?_)
  exact le_of_eq (by ring)

private lemma entry_div (hd : 0 < δ) {i j : ι} (he : δ ≤ |e i-e j|) (Y : Mat ι) :
    ‖Y i j / ((e i:ℂ)-(e j:ℂ))‖ ≤ ‖Y‖ / δ := by
  rw [norm_div,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact div_le_div₀ (norm_nonneg _) (entry_le_opNorm _ _ _) hd he

lemma step_zero (h : Separated e s δ) (hd : 0 < δ) (A : Mat ι) :
    ‖step e s A 0‖ ≤ dim ι * (2 * ‖A‖ / δ) := by
  apply norm_le_entries (by positivity)
  intro i j
  rw [step,Matrix.of_apply]
  split
  · simp only [mul_zero,Matrix.zero_apply,neg_zero,ite_self,norm_zero]
    positivity
  · rename_i hij
    rw [add_zero]
    exact (entry_div hd (h.cross i j hij) _).trans
      (div_le_div_of_nonneg_right ((step_comm_le _ _).trans
        (mul_le_of_le_one_right (by positivity) (select_norm s))) hd.le)

lemma step_change (h : Separated e s δ) (hd : 0 < δ) (A : Mat ι)
    (hx : ‖X‖ ≤ r) (hy : ‖Y‖ ≤ r) :
    ‖step e s A X - step e s A Y‖ ≤ dim ι * ((2*r + 2*‖A‖/δ) * ‖X-Y‖) := by
  have hr := (norm_nonneg _).trans hx
  apply norm_le_entries (by positivity)
  intro i j
  rw [Matrix.sub_apply,step,step,Matrix.of_apply,Matrix.of_apply]
  split
  · have he : ‖(X*X) i j - (Y*Y) i j‖ ≤ (2*r + 2*‖A‖/δ) * ‖X-Y‖ := by
      rw [← Matrix.sub_apply]
      refine (entry_le_opNorm _ _ _).trans ?_
      rw [show X*X - Y*Y = X * (X-Y) + (X-Y) * Y by noncomm_ring]
      refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      exact (add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hy (norm_nonneg _))).trans (by
          rw [add_mul]
          linarith [mul_nonneg (by positivity : 0 ≤ 2*‖A‖/δ) (norm_nonneg (X-Y))])
    split
    · rwa [← neg_sub',norm_neg]
    · exact he
  · rename_i hij
    rw [← sub_div,← Matrix.sub_apply,show (select s + X)*A - A*(select s + X) -
      ((select s + Y)*A - A*(select s + Y)) = (X-Y)*A - A*(X-Y) by noncomm_ring]
    refine (entry_div hd (h.cross i j hij) _).trans
      ((div_le_div_of_nonneg_right (step_comm_le _ _) hd.le).trans ?_)
    rw [add_mul, div_mul_eq_mul_div]
    exact le_add_of_nonneg_left (by positivity)

namespace Small

variable (h : Small A δ r)
include h

lemma close : 2 * dim ι * ‖A‖ / δ ≤ r/2 := by
  rw [div_le_iff₀ h.gap]
  linarith [h.norm]

lemma lip (hs : Separated e s δ) (hx : ‖X‖ ≤ r) (hy : ‖Y‖ ≤ r) :
    ‖step e s A X - step e s A Y‖ ≤ (1/2:ℝ) * ‖X-Y‖ := by
  refine (step_change hs h.gap A hx hy).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_add,← mul_div_assoc,mul_left_comm (dim ι) 2 ‖A‖,← mul_assoc 2 (dim ι)]
  linarith [h.close,h.half,h.scaled]

lemma bound (hs : Separated e s δ) (hx : ‖X‖ ≤ r) : ‖step e s A X‖ ≤ r := by
  have h0 : ‖step e s A 0‖ ≤ r/2 :=
    (step_zero hs h.gap _).trans (by convert h.close using 1; ring)
  have h1 := h.lip hs hx (show ‖(0:Mat ι)‖ ≤ r from norm_zero.trans_le h.radius)
  rw [sub_zero] at h1
  linarith [norm_le_norm_sub_add (step e s A X) (step e s A 0)]

end Small

end Spectral

end Mbl.Heisenberg
