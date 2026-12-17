import Kpz.ThermalCells.Displacement

/-!
# Passing a local conjugation identity to Taylor coefficients

It is enough to know that the leading coefficients of the bulk and
endpoint terms commute with the unused part of the sweep. All terms
of higher order can be discarded together.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Displacement

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P Q E F H W X Y : ℝ → Mat ι} {n : ℕ}

lemma smooth_source (h : Smooth P) : Smooth (source P) :=
  ((smooth_star h).mul (smooth_deriv h)).neg

lemma smooth_velocity (h : Smooth P) : Smooth (velocity P) :=
  (smooth_deriv h).mul (smooth_star h)

lemma velocity_map (A : Mat ι →ₐ[ℂ] Mat κ) (ha : ∀ X, A Xᴴ = (A X)ᴴ)
    (h : Smooth P) (z : ℝ) :
    velocity (fun t => A (P t)) z = A (velocity P z) := by
  have he := iterated_linear (A.toLinearMap.restrictScalars ℝ) h 1 z
  rw [iteratedDeriv_one,iteratedDeriv_one] at he
  rw [velocity,velocity,map_mul,ha]
  exact congrArg (· * (A (P z))ᴴ) he

lemma source_map (A : Mat ι →ₐ[ℂ] Mat κ) (ha : ∀ X, A Xᴴ = (A X)ᴴ)
    (h : Smooth P) (z : ℝ) :
    source (fun t => A (P t)) z = A (source P z) := by
  have he := iterated_linear (A.toLinearMap.restrictScalars ℝ) h 1 z
  rw [iteratedDeriv_one,iteratedDeriv_one] at he
  rw [source,source,map_neg,map_mul,ha]
  exact congrArg (fun M => -((A (P z))ᴴ * M)) he

lemma smooth_Ad (hP : Smooth P) (hX : Smooth X) :
    Smooth (fun t => Ad (P t) (X t)) :=
  (hP.mul hX).mul (smooth_star hP)

lemma same_Ad (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) (h : Same n X Y) :
    Same n (fun t => Ad (P t) (X t)) (fun t => Ad (P t) (Y t)) :=
  (h.left hX hY hP).right (hP.mul hX) (hP.mul hY) (smooth_star hP)

def conjugate (A : Mat ι) : Mat ι →ₗ[ℝ] Mat ι where
  toFun := Ad A
  map_add' := Ad_add A
  map_smul' r X := by rw [Ad,Ad,Matrix.mul_smul,Matrix.smul_mul]; rfl

omit [DecidableEq ι] in
lemma Ad_derivative (A : Mat ι) (hX : Smooth X) (n : ℕ) :
    iteratedDeriv n (fun t => Ad A (X t)) 0 = Ad A (iteratedDeriv n X 0) :=
  iterated_linear (conjugate A) hX n 0

/-- Here H and E,F are the desired bulk and two endpoint terms.
The exact identity may contain the extra conjugations by P and Q. -/
theorem jet (U V : Mat ι) (hP : Smooth P) (hQ : Smooth Q)
    (hW : Smooth W) (hX : Smooth X) (hY : Smooth Y)
    (hH : Smooth H) (hE : Smooth E) (hF : Smooth F)
    (hw : Same n W H) (hx : Same n X E) (hy : Same n Y F)
    (hp : ∀ z, Ad (P z) (E z) = E z) (hq : ∀ z, Ad (Q z) (H z) = H z)
    (he : ∀ z, Ad U (W z + Ad (P z) (X z)) = Ad V (Y z) + Ad (Q z) (W z)) :
    Ad U (iteratedDeriv n H 0 + iteratedDeriv n E 0) =
    Ad V (iteratedDeriv n F 0) + iteratedDeriv n H 0 := by
  have h₁ := (same_Ad hP hX hE hx).trans (Same.of_eq hp)
  have h₂ := (same_Ad hQ hW hH hw).trans (Same.of_eq hq)
  have hl := same_Ad (show Smooth (fun _ : ℝ => U) from contDiff_const)
    (hW.add (smooth_Ad hP hX)) (hH.add hE)
    (hw.add h₁ hW hH (smooth_Ad hP hX) hE)
  have hv : Smooth (fun _ : ℝ => V) := contDiff_const
  have hr := (same_Ad hv hY hF hy).add h₂ (smooth_Ad hv hY) (smooth_Ad hv hF)
    (smooth_Ad hQ hW) hH
  have e := (hl.symm.trans ((Same.of_eq he).trans hr)) n le_rfl
  rw [Ad_derivative U (hH.add hE), iteratedDeriv_fun_add (smooth_at hH n _) (smooth_at hE n _),
    iteratedDeriv_fun_add (smooth_at (smooth_Ad hv hF) n _) (smooth_at hH n _),
    Ad_derivative V hF] at e
  exact e

end Displacement
end Kpz.Yangian.Cells
