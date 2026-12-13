module

public import Kpz.Profile.WaveUniformCompress

/-!
# The two directions of quotient transport

For a sequence of independent sites, one follows each required
nested pair of planes separately. The two paths for any column
use the same duration and have complementary starting ranks.
-/

@[expose] public section

noncomputable section

open Matrix Real MeasureTheory Filter

namespace Kpz.Profile.UniformColour.Certificate.Angular

open RankOne

variable {n m k : ℕ} {A B G U V : SquareMatrix n}

lemma inverse_det (ha : A.det ≠ 0) : A⁻¹.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha))

lemma dual_eq (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (he : G * V = U * A) :
    G⁻¹ᴴ * V = U * A⁻¹ᴴ := by
  have hh := congrArg (fun M : SquareMatrix n => M⁻¹ᴴ) he
  simpa only [Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hv,Matrix.inv_eq_left_inv hu,
    conjTranspose_mul,conjTranspose_conjTranspose] using hh

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {t : ℝ}

/-- An orthonormal starting basis and the product transporting it.
No common choice of intermediate bases across different pairs is
needed. -/
def Paths (ν : Measure Ξ) (V G : Ξ → SquareMatrix n) (t : ℝ) : Prop :=
  ∀ (r : ℕ) (a : ℝ) (f : Fin (r+1) → Fin n), Function.Injective f →
    ∃ H : Ξ → SquareMatrix n, Track ν (fun x => (V x).submatrix id f) a H t ∧ H =ᵐ[ν] G

namespace Partition

variable (P : Partition n m) {V G U A : Ξ → SquareMatrix n}

theorem driven (h : Paths ν V G t) (h' : Paths ν V (fun x => (G x)⁻¹ᴴ) t)
    (hr : ∀ᵐ x ∂ν, (U x)ᴴ * U x = 1 ∧ (V x)ᴴ * V x = 1 ∧
      G x * V x = U x * A x ∧ (A x).BlockTriangular P.label ∧ (A x).det ≠ 0) :
    Driven ν (fun x => P.centred (A x) t) t P.k := by
  apply Driven.of_tracks
  intro j
  let p := P.lo (P.label j)
  let stop := P.hi (P.label j)
  let a := P.rate (P.label j)
  let J := P.forward j
  let K := P.backward j
  obtain ⟨H,hH,eH⟩ := h p a J.idx J.inj
  obtain ⟨L,hL,eL⟩ := h' (n-stop) (-a) K.idx K.inj
  refine ⟨p,stop-p,n-stop,_,_,H,L,?_,?_,hH,hL,?_,?_⟩
  · exact Nat.sub_le_iff_le_add.mpr (by rw [add_comm]; exact P.length _)
  · have hl : p ≤ stop := (P.inside j).1.trans (P.inside j).2.le
    have hu : stop ≤ n := P.range _
    omega
  · filter_upwards [hr,eH] with x hx ex
    obtain ⟨hu,_,he,ha,hd⟩ := hx
    change ∃ (y : Fin n → ℂ) (R : SquareMatrix n), Residual (H x * J.frame (V x)) y ∧
      Rᴴ * R = 1 ∧ ∀ i, P.centred (A x) t i j = (exp (-a*t) : ℂ) * (R *ᵥ y) i
    rw [ex]
    exact J.projected ha hd hu he _ (fun i => P.centred_column _ _ _ _)
  filter_upwards [hr,eL] with x hx ex
  obtain ⟨hu,hv,he,ha,hd⟩ := hx
  change ∃ (y : Fin n → ℂ) (R : SquareMatrix n), Residual (L x * K.frame (V x)) y ∧
    Rᴴ * R = 1 ∧ ∀ i, (P.centred (A x) t)⁻¹ᴴ i j = (exp (-(-a)*t) : ℂ) * (R *ᵥ y) i
  rw [ex]
  exact K.projected (P.toGroups.reverse_upper ha) (det_adjoint (inverse_det hd)) hu
    (dual_eq hu hv he) _ (fun i => P.dual_column ha hd _ _ _)

theorem driven_transport {B : Ξ → SquareMatrix n}
    (h : Paths ν (fun x => QR.orth (B x)) G t)
    (h' : Paths ν (fun x => QR.orth (B x)) (fun x => (G x)⁻¹ᴴ) t)
    (hr : ∀ᵐ x ∂ν, (G x).det ≠ 0 ∧ (B x).det ≠ 0) :
    Driven ν (fun x => P.centred (QR.transport (G x) (B x)) t) t P.k := by
  refine P.driven (U := fun x => QR.orth (G x * B x)) h h' ?_
  filter_upwards [hr] with x hx
  obtain ⟨hg,hb⟩ := hx
  have hd := det_mul_ne hg hb
  have hu := QR.iso (QR.square hd)
  refine ⟨hu,QR.iso (QR.square hb),?_,
    P.toGroups.blocks_mono P.ordered (QR.transport_upper hd),QR.transport_det hg hb⟩
  rw [QR.transport,Matrix.mul_assoc _ (G x),sandwich hu]

lemma centred_ratio {A C : SquareMatrix n} (hc : C.BlockTriangular P.label) (hd : C.det ≠ 0) (s t : ℝ) :
    (P.blocks C)⁻¹ * P.blocks A =
      (P.centred C t)⁻¹ * P.centred A s * P.shift (s-t) := by
  rw [centred,centred,Matrix.mul_inv_rev,P.shift_inverse,neg_neg,
    ← P.toGroups.blocks_inverse hc hd,P.shift_commute,Matrix.mul_assoc _ (P.shift t),
    ← Matrix.mul_assoc (P.shift t),P.shift_commute,Matrix.mul_assoc (P.blocks A),
    ← P.shift_add,Matrix.mul_assoc,Matrix.mul_assoc,← P.shift_add,
    show t + -s + (s-t) = 0 by ring,P.shift_zero,Matrix.mul_one]
end Partition

end Kpz.Profile.UniformColour.Certificate.Angular
