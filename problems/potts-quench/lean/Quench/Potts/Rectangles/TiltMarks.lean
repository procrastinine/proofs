module

public import Quench.Potts.Marks.TiltSquare
public import Quench.Potts.RowTwoRotation
public import Quench.Potts.Marks.Projection

/-!
# Exact spectral formula for two marks on a tilted torus

Removing the bulk free energy preserves rotation since the scalar
factor only depends on the area. On the middle line of the strip the
paired transfer has nonnegative eigenvalues, so both signs of every
physical spatial phase are available by exchanging the marks.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix Real

variable {C : Type*} [Fintype C] [DecidableEq C]
  {m n : ℕ} {l : ℝ} {P : Bulk l} {S : RowSpectrum C n}

local notation "X" => (Fin n → C)

def markMatrix (C : Type*) [Fintype C] [DecidableEq C] (P : Bulk l) (n : ℕ) (w : ℝ) :=
  ((exp (-(2*(n:ℝ)) * (P.φ (obliquePoint w)).re) : ℝ) : ℂ) •
    barePair C n l (obliquePoint w)

theorem marked_rotate [NeZero n] [NeZero m] (P : Bulk l) (w : ℝ)
    (f g : C → ℂ) (i : Fin m) (j : Fin n) :
    twoMarks (markMatrix C P n w) f g i j = twoMarks (markMatrix C P m w) f g j i := by
  rw [markMatrix,markMatrix,twoMarks_smul,twoMarks_smul,barePair_rotate_two,
    ← Complex.ofReal_pow,← Complex.ofReal_pow, ← exp_nat_mul, ← exp_nat_mul]
  ring_nf

namespace RowSpectrum

theorem marked_action [Nonempty C] (D : Calibrated C P) (w : ℝ) (i : X) :
    markMatrix C P n w *ᵥ (S.line i).v = (S.tiltBase P w i : ℂ) • (S.line i).v := by
  rw [markMatrix,Matrix.smul_mulVec,barePair,← mulVec_mulVec,
    power_eigen ((S.line i).entire_action l (obliquePoint w)), mulVec_smul,
    (S.line i).shift_eigen,smul_smul (_ ^ 2),mul_comm (_ ^ 2),
    (S.line i).entire_paired D.count D.ang D.acute (oblique_re w),smul_smul,
    tiltBase,RowLine.bare,norm_mul,mul_pow,Complex.norm_exp,← exp_nat_mul]
  simp only [Complex.mul_re,Complex.neg_re,Complex.natCast_re,Complex.neg_im,
    Complex.natCast_im,neg_zero,zero_mul,sub_zero,Nat.cast_ofNat,Complex.ofReal_mul]
  ring_nf

theorem Orthonormal.marked_trace (h : S.Orthonormal)
    (A : Matrix X X ℂ) (τ : X → ℝ)
    (he : ∀ i, A *ᵥ (S.line i).v = (τ i : ℂ) • (S.line i).v)
    (f g : X → ℝ) (t s : ℕ) :
    trace ((diagonal f).map Complex.ofReal * A^t * (diagonal g).map Complex.ofReal * A^s) =
      ∑ i, ∑ j, ((τ i^s * τ j^t : ℝ) : ℂ) *
        (S.entry f i j * star (S.entry g i j)) := by
  rw [h.trace_eq]
  refine sum_congr rfl fun i _ => ?_
  erw [← Matrix.mulVec_mulVec,power_eigen (he i),Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    ← h.resolve ((diagonal g).map Complex.ofReal *ᵥ (S.line i).v),
    Matrix.mulVec_sum, Matrix.mulVec_sum, dotProduct_smul, dotProduct_sum,
    smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  erw [Matrix.mulVec_smul,power_eigen (he j),Matrix.mulVec_smul,
    Matrix.mulVec_smul,dotProduct_smul,dotProduct_smul,← S.entry_swap g i j]
  simp only [entry,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem Orthonormal.marked_expansion [Nonempty C] [NeZero n] [NeZero m]
    (h : S.Orthonormal) (D : Calibrated C P) (f : C → ℝ) (w : ℝ)
    (i : Fin m) (p : Fin n) :
    twoMarks (markMatrix C P n w) (fun c => (f c : ℂ)) (fun c => (f c : ℂ)) i p =
      ∑ a, ∑ b, ((S.tiltBase P w a^(m-i.val) * S.tiltBase P w b^i.val *
        ‖S.spin f a b‖^2 : ℝ) : ℂ) * star (S.ratio a b ^ p.val) := by
  have hd (r : Fin n) : Twist.site r (fun c => (f c : ℂ)) =
      (diagonal (fun x : X => f (x r))).map Complex.ofReal := by
    ext
    simp [Twist.site,diagonal_apply,apply_ite Complex.ofReal]
  rw [twoMarks,hd,hd,h.marked_trace _ _ (marked_action (S := S) D w)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [S.spin_site f a b p, star_mul, Complex.ofReal_mul]
  change _ * (S.spin f a b * _) = _
  have he : S.spin f a b * star (S.spin f a b) = ((‖S.spin f a b‖^2:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, Complex.ofReal_mul,← he]
  ring

end RowSpectrum

end Quench.Potts
