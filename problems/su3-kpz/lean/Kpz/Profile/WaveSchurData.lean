module

public import Kpz.Profile.WaveSchurMultiplier

/-!
# The shift and its reflection coefficients
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine

open UniformColour.Certificate.Square.Circle

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}

def bOp (b : ℝ → ℕ → ℝ) (x : ℝ) := diag (fun n => b x (n+1))

def cOp (b : ℝ → ℕ → ℝ) (x : ℝ) := diag (b x)

def rOp (b : ℝ → ℕ → ℝ) (x : ℝ) := diag (radius (b x))

def uOp (b : ℝ → ℕ → ℝ) (x : ℝ) := forward * rOp b x

include h

lemma b_diag (hx : 0 ≤ x) : acts (bOp b x) (fun n => b x (n+1)) :=
  diag_spec _ zero_le_one (fun _ => h.bounded _ hx _)

lemma c_diag (hx : 0 ≤ x) : acts (cOp b x) (b x) := diag_spec _ zero_le_one (h.bounded _ hx)

lemma rad_sq (hx : 0 ≤ x) (i : ℕ) : radius (b x) i ^ 2 = 1 - b x (i+1)^2 :=
  Real.sq_sqrt (h.factor hx (i+1)).1

lemma rad_le (hx : 0 ≤ x) (i : ℕ) : |radius (b x) i| ≤ 1 := by
  nlinarith [sq_abs (radius (b x) i),rad_sq h hx i,sq_nonneg (b x (i+1))]

lemma r_diag (hx : 0 ≤ x) : acts (rOp b x) (radius (b x)) :=
  diag_spec _ zero_le_one (rad_le h hx)

lemma u_std (hx : 0 ≤ x) (n : ℕ) : uOp b x (std n) = radius (b x) n • std (n+1) := by
  rw [uOp,mul_apply_eq_comp,r_diag h hx n,ContinuousLinearMap.map_smul_of_tower,forward_std]

lemma u_back (hx : 0 ≤ x) (n : ℕ) :
    star (uOp b x) (std (n+1)) = radius (b x) n • std n := by
  rw [uOp,star_mul,(r_diag h hx).self.star_eq,mul_apply_eq_comp,forward_star,r_diag h hx n]

omit h in
lemma u_zero : star (uOp b x) (std 0) = 0 := by
  rw [uOp,star_mul,mul_apply_eq_comp,forward_zero,map_zero]

def data : Coordinates Seq where
  v := std
  ortho := std.orthonormal
  U := uOp b
  B := bOp b
  C := cOp b
  u := fun t => radius (b t)
  b := b
  selfB := fun _ hx => (b_diag h hx).self
  selfC := fun _ hx => (c_diag h hx).self
  forward := fun _ hx => u_std h hx
  backward := fun _ hx => u_back h hx
  first := fun _ hx => b_diag h hx
  second := fun _ hx => c_diag h hx

end Kpz.Profile.Schur.HalfLine
