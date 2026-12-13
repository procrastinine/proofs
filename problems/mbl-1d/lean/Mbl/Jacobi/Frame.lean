module

public import Mbl.Jacobi.Cofactor
public import Mbl.Probability.Occupation

/-!
# Orthogonal frames with first variations

In a finite-dimensional real symmetric pencil, an orthonormal family of
eigenvectors and a compatible first variation satisfy polynomial
equations. These equations provide witnesses in the concentration
argument, so an eigenbasis need never be chosen measurably. The family
can be incomplete, and no hypothesis on multiplicity is needed.
-/

@[expose] public section
noncomputable section

open Matrix Finset Function TrivSqZeroExt

namespace Mbl.Jacobi

open Probability

variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

/-- Energies, their rates, eigenvectors, and their variations, in order. -/
abbrev FrameData (I J : Type*) :=
  (J → ℝ) × (J → ℝ) × (J → I → ℝ) × (J → I → ℝ)

/-- The base operator is A plus the random diagonal x. The symmetric
matrix V specifies the direction in which rates are taken. -/
def Frame (A V : Matrix I I ℝ) (x : I → ℝ) (z : FrameData I J) : Prop :=
  (∀ a b, z.2.2.1 a ⬝ᵥ z.2.2.1 b = if a = b then 1 else 0) ∧
  (∀ a b, z.2.2.1 a ⬝ᵥ z.2.2.2 b + z.2.2.2 a ⬝ᵥ z.2.2.1 b = 0) ∧
  (∀ a, (A + diagonal x) *ᵥ z.2.2.1 a = z.1 a • z.2.2.1 a) ∧
  ∀ a, (A + diagonal x) *ᵥ z.2.2.2 a + V *ᵥ z.2.2.1 a =
    z.1 a • z.2.2.2 a + z.2.1 a • z.2.2.1 a

namespace Frame

variable {A V : Matrix I I ℝ} {x : I → ℝ} {z : FrameData I J}

/-- Combine each base entry with its first variation. -/
def operator (A V : Matrix I I ℝ) := Matrix.of fun i j => dual (A i j) (V i j)

def vector (z : FrameData I J) (a : J) (i : I) :=
  dual (z.2.2.1 a i) (z.2.2.2 a i)

def level (z : FrameData I J) (a : J) := dual (z.1 a) (z.2.1 a)

lemma orthogonal (h : Frame A V x z) (a b : J) :
    vector z a ⬝ᵥ vector z b = if a = b then 1 else 0 := by
  apply TrivSqZeroExt.ext
  · simpa only [vector, dotProduct, fst_sum, fst_mul, dual_fst,
      apply_ite TrivSqZeroExt.fst, fst_one, fst_zero] using h.1 a b
  · simpa only [vector, dotProduct, snd_sum, DualNumber.snd_mul, dual_fst, dual_snd,
      apply_ite TrivSqZeroExt.snd, snd_one, snd_zero, ite_self, sum_add_distrib] using h.2.1 a b

lemma eigen (h : Frame A V x z) (a : J) :
    (operator A V + diagonal (fun i => dual (x i) 0)) *ᵥ vector z a =
      level z a • vector z a := by
  rw [add_mulVec]
  funext i
  rw [Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  apply TrivSqZeroExt.ext
  · have hh := congrFun (h.2.2.1 a) i
    rw [add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hh
    simpa only [operator, vector, level, mulVec, dotProduct, Matrix.of_apply, fst_add, fst_sum,
      fst_mul, dual_fst] using hh
  · have hh := congrFun (h.2.2.2 a) i
    rw [add_mulVec, Pi.add_apply, Pi.add_apply, Pi.add_apply, mulVec_diagonal,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, add_right_comm] at hh
    simpa only [operator, vector, level, mulVec, dotProduct, Matrix.of_apply, snd_add, snd_sum,
      DualNumber.snd_mul, dual_fst, dual_snd, zero_mul, add_zero, sum_add_distrib] using hh

lemma transition (hA : A.IsHermitian) (hV : V.IsHermitian)
    (x : I → ℝ) (j : I) {s t : ℝ} {z w : FrameData I J}
    (hz : Frame A V (update x j s) z) (hw : Frame A V (update x j t) w) (a b : J) :
    dual (s - t) 0 * (vector z a j * vector w b j) =
      (level z a - level w b) * (vector z a ⬝ᵥ vector w b) := by
  have hs : (operator A V).IsSymm := by
    apply Matrix.ext
    intro i k
    simp only [operator, transpose_apply, Matrix.of_apply, hA.isSymm.apply i k,
      hV.isSymm.apply i k]
  have hh (r : ℝ) :
      (fun i => dual (update x j r i) 0) =
        update (fun i => dual (x i) 0) j (dual r 0) := by
    funext i
    by_cases h : i = j <;> simp [h]
  have ha := hz.eigen a
  have hb := hw.eigen b
  rw [hh] at ha hb
  have hst : dual (s - t) 0 = dual s 0 - dual t 0 := by
    apply TrivSqZeroExt.ext <;> simp
  rw [hst]
  exact symmetric_difference hs _ j ha hb

variable [Fintype J]

/-- A weighted energy and its response in any symmetric direction. -/
def energy (d : J → ℝ) (z : FrameData I J) := ∑ a, d a * z.1 a

def rate (d : J → ℝ) (z : FrameData I J) := ∑ a, d a * z.2.1 a

/-- The diagonal response at a site and its variation. -/
def mass (d : J → ℝ) (j : I) (z : FrameData I J) := ∑ a, d a * z.2.2.1 a j ^ 2

def mixed (d : J → ℝ) (j : I) (z : FrameData I J) :=
  ∑ a, d a * (2 * z.2.2.1 a j * z.2.2.2 a j)

theorem test {X : Type*} {d : J → ℝ} {L : ℕ} (hd : OccupationSum d L)
    (hA : A.IsHermitian) (hV : V.IsHermitian)
    (x : I → ℝ) (j : I) (s : X → ℝ) (z : X → FrameData I J)
    (h : ∀ y, Frame A V (update x j (s y)) (z y)) :
    RealTest s (energy d ∘ z) (rate d ∘ z) (mass d j ∘ z) (mixed d j ∘ z)
      (OccupationSum.rankBound (Fintype.card I) L) :=
  hd.test s (vector ∘ z) (level ∘ z) j
    (fun y => (h y).orthogonal) (fun y w => transition hA hV x j (h y) (h w))

end Frame

end Mbl.Jacobi
