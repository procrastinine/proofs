import Kpz.YangianCorrected.SpinSensor
import Kpz.YangianCorrected.AtlasRename

/-!
# Measuring on part of a window

The rotation of a tensor product factors over its two parts.
Consequently a measurement supported on the first part recovers
the same entries as it would on that part alone.
-/

noncomputable section
open Matrix Finset Kpz.Profile Kpz.Setting
open scoped Kronecker
namespace Kpz.Yangian.Corrected.Spin
open Fundamental

variable {ω κ ν : Type} [Fintype ω] [DecidableEq ω] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  {C : Type*} [CommRing C] [Algebra ℂ C] {g : Block C} {R : Subalgebra ℂ C}
  {S : Triple (Matrix ω ω ℂ)}

variable {T : Triple (Matrix ν ν ℂ)} {ι : Type} {D : ι → Matrix ω ω ℂ} {b : Bool}

theorem Atlas.rename_action (A : Atlas S) (e : ν ≃ ω) (h : ∀ i, T i = (S i).submatrix e e) :
    (A.rename e h).action g = (A.action g).submatrix e e := by
  ext x y
  simp only [Atlas.action,Matrix.submatrix_apply,Matrix.sum_apply]
  exact sum_congr rfl fun i _ => rfl

theorem Pure.rename {n : ℕ} (hp : Pure S n) (e : ν ≃ ω) (h : ∀ i, T i = (S i).submatrix e e) :
    Pure T n := by
  obtain ⟨A,ha⟩ := hp
  refine ⟨A.rename e h,?_⟩
  rw [A.rename_action e h,ha]
  ext x y
  simp [Matrix.one_apply]

theorem Reads.rename (hr : Reads S D b) (e : ν ≃ ω) (h : ∀ i, T i = (S i).submatrix e e) :
    Reads T (fun i => (D i).submatrix e e) b := by
  intro B _ _ A g R hg hm
  have he (a) : S a = (T a).submatrix e.symm e.symm := by ext; simp [h]
  refine hr (A.rename e.symm he) g R hg fun i x y => ?_
  have hd : extend B (D i) = (extend B ((D i).submatrix e e)).submatrix e.symm e.symm := by
    ext; simp [extend]
  rw [readAt,A.rename_action,A.rename_action,hd,submatrix_mul_equiv,submatrix_mul_equiv]
  exact hm i (e.symm x) (e.symm y)

theorem read_pair (A : Atlas S) (B : Atlas T) (hg : g 0 0*g 1 1-g 0 1*g 1 0 = 1)
    (X : Matrix ω ω ℂ) :
    readAt (A.pair B) g (X ⊗ₖ (1:Matrix ν ν ℂ)) = readAt A g X ⊗ₖ (1:Matrix ν ν C) := by
  rw [readAt,A.pair_action,A.pair_action,extend_kronecker,extend_one,← mul_kronecker_mul,
    ← mul_kronecker_mul,Matrix.mul_one,B.left hg]
  rfl

theorem Reads.pair [Nonempty ν] (hr : Reads S D b) (A : Atlas S) (B : Atlas T) :
    Reads (pairSpin S T) (fun i => D i ⊗ₖ (1:Matrix ν ν ℂ)) b := by
  intro F _ _ W g R hg hm
  obtain ⟨z⟩ := ‹Nonempty ν›
  refine hr A g R hg fun i x y => ?_
  have h := hm i (x,z) (y,z)
  have he : readAt W g (D i ⊗ₖ (1:Matrix ν ν ℂ)) = readAt (A.pair B) g (D i ⊗ₖ (1:Matrix ν ν ℂ)) := by
    rw [readAt,W.unique (A.pair B) hg,W.unique (A.pair B) (sharp_det hg)]
    rfl
  simpa [he,read_pair A B hg] using h

end Kpz.Yangian.Corrected.Spin
