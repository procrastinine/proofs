module

public import Mbl.Probability.Quasimode
public import Mbl.Probability.Kernel
public import Mbl.Probability.Disorder

/-!
# A covering bound for rectangular pencils

We test a parameter by vectors that the matrix and its adjoint map close
to zero. The number of intervals depends only on the rank of the slope.
The vectors can be chosen anew at each point and there is no constraint
on the other singular values.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

open Packet

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Left and right approximate null vectors detected by a matrix element
of the direction B. -/
def SingularVisible (H B : Matrix ι κ ℂ) (w z : ℝ) : Prop :=
  ∃ (x : ι → ℂ) (y : κ → ℂ), size x = 1 ∧ size y = 1 ∧
    size (Hᴴ *ᵥ x) ≤ w ∧ size (H *ᵥ y) ≤ w ∧ z ≤ ‖star x ⬝ᵥ B *ᵥ y‖

lemma KernelRank.matrix {X : Type*} (B : Matrix ι κ ℂ) (x : X → ι → ℂ) (y : X → κ → ℂ) :
    KernelRank (fun s t => star (x s) ⬝ᵥ B *ᵥ y t) B.rank := by
  let E := LinearMap.range B.mulVecLin
  let a (s : X) : E →ₗ[ℂ] ℂ :=
    { toFun v := star (x s) ⬝ᵥ v.val
      map_add' u v := dotProduct_add _ _ _
      map_smul' c v := dotProduct_smul _ _ _ }
  let b (t : X) : E := ⟨B *ᵥ y t, y t, rfl⟩
  exact KernelRank.of_linear a b (fun _ _ => rfl)

theorem singular_cross {H G D : Matrix ι κ ℂ} {s t w : ℝ}
    (h : H - G = ((s - t : ℝ) : ℂ) • D) {x : ι → ℂ} {y : κ → ℂ}
    (hx : size x = 1) (hy : size y = 1)
    (ha : size (Hᴴ *ᵥ x) ≤ w) (hb : size (G *ᵥ y) ≤ w) :
    ‖star x ⬝ᵥ D *ᵥ y‖ * |s - t| ≤ 2 * w := by
  have he : ((s - t : ℝ) : ℂ) * (star x ⬝ᵥ D *ᵥ y) =
      star (Hᴴ *ᵥ x) ⬝ᵥ y - star x ⬝ᵥ G *ᵥ y := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, ← dotProduct_sub,
      ← sub_mulVec, h, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [mul_comm, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, he, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((dot_bound _ _).trans ?_)
    ((dot_bound _ _).trans ?_))
  · rwa [hy, mul_one]
  · rwa [hx, one_mul]

/-- No Hermiticity or square shape is required. -/
theorem affine_singular_cover (A B : Matrix ι κ ℂ) {w z : ℝ} (hw : 0 < w) (hz : 0 < z) :
    ∃ t : Finset ℝ, t.card ≤ 2 * B.rank ∧
      {s : ℝ | SingularVisible (A + (s : ℂ) • B) B w z} ⊆
        ⋃ c ∈ t, Set.Icc (c - 4 * w / z) (c + 4 * w / z) := by
  let E := {s : ℝ | SingularVisible (A + (s : ℂ) • B) B w z}
  choose x y hx hy ha hb hv using
    fun s : E => (show SingularVisible (A + (s.val : ℂ) • B) B w z from s.property)
  have hc (s t : E) : ‖star (x s) ⬝ᵥ B *ᵥ y t‖ * |s.val - t.val| ≤ 2 * w := by
    refine singular_cross ?_ (hx s) (hy t) (ha s) (hb t)
    rw [add_sub_add_left_eq_sub, Complex.ofReal_sub, sub_smul]
  obtain ⟨t,ht,_,hs⟩ := (KernelRank.matrix B x y).cover Subtype.val hw hz hv hc
  exact ⟨t, ht, fun s h => hs ⟨⟨s,h⟩,rfl⟩⟩

theorem affine_singular_measure (A B : Matrix ι κ ℂ)
    {μ : Measure ℝ} {q : ℝ → ℝ≥0∞} (hμ : IntervalBound μ q)
    {w z : ℝ} (hw : 0 < w) (hz : 0 < z) :
    μ {s : ℝ | SingularVisible (A + (s : ℂ) • B) B w z} ≤
      2 * B.rank * q (8 * w / z) := by
  obtain ⟨_,ht,hc⟩ := affine_singular_cover A B hw hz
  have h := hμ.of_cover (by positivity) ht hc
  rw [show 2 * (4 * w / z) = 8 * w / z by ring] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end Mbl.Probability
