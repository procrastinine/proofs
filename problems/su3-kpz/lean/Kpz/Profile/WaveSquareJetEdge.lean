module

public import Kpz.Profile.WaveSquareEdgeSize
public import Kpz.Profile.WaveSquareJetRemainder
public import Kpz.Profile.WaveSquareMatrixResponse
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The two orientations of a short edge

In either orientation the first derivative is determined by a common
skew-Hermitian matrix. For the quadratic term the inverse path instead
uses the conjugate transpose of the original coefficient.
-/

@[expose] public section

noncomputable section

open Matrix Metric MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

open Increments

variable {n : ℕ} {B : Edge n}

structure Ready (B : Edge n) : Prop where
  special : Special (value B)
  start : value B 0 = 1

lemma Factorization.ready {A : Table n} (h : A.Factorization) (e o : Bool) :
    Ready (edge e o A) := ⟨h.special e o,h.origin e o⟩

def view (b : Bool) (B : Edge n) (z : ℂ) := if b then (value B (conj z))ᴴ else value B z

def jet (B : Edge n) : MatrixAt n := Matrix.of fun i j => -deriv (fun z => value B z i j) 0

def bend (b : Bool) (B : Edge n) : MatrixAt n :=
  Matrix.of fun i j => Increments.coeff (fun z => view b B z i j)

lemma Ready.view_regular (h : Ready B) (b : Bool) (i j : Fin n) :
    Differentiable ℂ (fun z => view b B z i j) := by
  intro z
  cases b
  · exact h.special.analytic z i j
  simpa only [starRingEnd_self_apply] using!
    (h.special.analytic (conj z) j i).conj_conj

lemma Ready.view_zero (h : Ready B) (b : Bool) : view b B 0 = 1 := by
  cases b <;> simp [view,h.start]

lemma Ready.skew (h : Ready B) : (jet B)ᴴ = -jet B := by
  have hu : HasDerivAt (value B) (-(jet B)) 0 := by
    apply matrix_deriv
    intro i j
    rw [Matrix.neg_apply,jet,Matrix.of_apply,neg_neg]
    exact (h.special.analytic 0 i j).hasDerivAt
  have hv : HasDerivAt (view true B) (-(jet B)ᴴ) 0 := by
    apply matrix_deriv
    intro i j
    simpa only [map_zero,Matrix.neg_apply,conjTranspose_apply,jet,Matrix.of_apply,
      star_neg,neg_neg] using! (h.special.analytic 0 j i).hasDerivAt.conj_conj
  have hp : (view true B * value B) = fun _ => 1 := funext fun z => h.special.reflect z
  have hd := (hv.mul hu).deriv
  rw [hp,deriv_const',h.view_zero,h.start,mul_one,one_mul] at hd
  exact neg_injective (eq_neg_of_add_eq_zero_left hd.symm)

lemma Ready.view_linear (h : Ready B) (b : Bool) (i j : Fin n) :
    deriv (fun z => view b B z i j) 0 = if b then jet B i j else -(jet B i j) := by
  cases b
  · exact (neg_neg _).symm
  change _ = jet B i j
  rw [← neg_neg (jet B i j),← Matrix.neg_apply,← h.skew]
  simpa only [map_zero,Matrix.neg_apply,conjTranspose_apply,jet,Matrix.of_apply,
    star_neg,neg_neg] using! (h.special.analytic 0 j i).hasDerivAt.conj_conj.deriv

lemma Ready.bend_dual (h : Ready B) : bend true B = (bend false B)ᴴ := by
  ext i j : 1
  let f := fun z => value B z j i
  have hd : Differentiable ℂ f := fun z => h.special.analytic z j i
  have he : deriv (fun z => view true B z i j) = fun z => conj (deriv f (conj z)) :=
    funext fun z => by simpa only [starRingEnd_self_apply] using!
      (hd (conj z)).hasDerivAt.conj_conj.deriv
  rw [bend,Matrix.of_apply,Increments.coeff,he]
  have hh : deriv (fun z => conj (deriv f (conj z))) 0 = conj (deriv (deriv f) 0) :=
    by simpa only [map_zero] using! (hd.deriv 0).hasDerivAt.conj_conj.deriv
  change _ = conj (deriv (deriv f) 0 / 2)
  rw [hh,map_div₀,map_ofNat]

lemma view_size (b : Bool) (B : Edge n) (i j : Fin n) (z : ℂ) (hz : ‖z‖ ≤ 5) :
    ‖view b B z i j‖ ≤ size 0 B := by
  cases b
  · exact entry_size 0 B i j (by simpa using hz)
  change ‖conj (value B (conj z) j i)‖ ≤ _
  rw [Complex.norm_conj]
  exact entry_size 0 B j i (by simpa using hz)

lemma Ready.jet_bound (h : Ready B) (i j : Fin n) : ‖jet B i j‖ ≤ size 0 B := by
  rw [jet,Matrix.of_apply,norm_neg]
  exact (Increments.coefficients (h.view_regular false i j) (size_pos _ _) (view_size _ _ _ _)).1

lemma Ready.bend_bound (h : Ready B) (b : Bool) (i j : Fin n) :
    ‖bend b B i j‖ ≤ size 0 B :=
  (Increments.coefficients (h.view_regular b i j) (size_pos _ _) (view_size _ _ _ _)).2.1

lemma Ready.expansion (h : Ready B) (b : Bool) (i j : Fin n) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖view b B z i j - (1:MatrixAt n) i j - z * (if b then jet B i j else -(jet B i j))
      - z^2 * bend b B i j‖ ≤ size 0 B*‖z‖^3 := by
  have he := (Increments.coefficients (h.view_regular b i j) (size_pos _ _) (view_size _ _ _ _)).2.2 z hz
  rw [h.view_zero,h.view_linear] at he
  exact he

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table
