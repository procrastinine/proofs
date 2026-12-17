import Kpz.Yangian.LieMetric

/-!
# End variations at a formal spectral parameter

For a sweep by an invertible matrix, a variation by multiplication at
the two ends pairs to zero against two interior tests. This calculation
is valid over any commutative coefficient ring. It can therefore be made
over a formal extension and then specialized at the regular point, even
when the two individual variations have no specialization there.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.Range.Row

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Algebra
variable {R : Type} [CommRing R]

/-- The end variations have already been multiplied by the inverses of
the corresponding unperturbed end blocks, on the outside. -/
def Split (M F O B : Matrix ι ι R) : Prop :=
  ∃ X Y, F * M - M * F = X * M + M * Y ∧ Commute X O ∧ Commute Y B

def test (M W F O B : Matrix ι ι R) : R :=
  trace (B * (F * (W * O * M) - (W * O * M) * F - W * (F * O - O * F) * M))

lemma Split.trace_zero {M W F O B : Matrix ι ι R} (hs : Split M F O B)
    (hw : W * M = 1) (hu : M * W = 1) : test M W F O B = 0 := by
  obtain ⟨X,Y,h,hx,hy⟩ := hs
  have hr : F * M = M * F + X * M + M * Y := by
    rw [add_assoc, ← h, add_sub_cancel]
  have hl : W * F = F * W + W * X + Y * W := by
    calc
      _ = W * (F*M) * W := by rw [mul_assoc, mul_assoc, hu, mul_one]
      _ = _ := by
        rw [hr, mul_add, mul_add, ← mul_assoc W M F, hw, one_mul, ← mul_assoc W M Y,
          hw, one_mul, add_mul, add_mul, mul_assoc W (X*M), mul_assoc X, hu, mul_one]
  have he : F * (W * O * M) - (W * O * M) * F - W * (F * O - O * F) * M =
      W * O * M * Y - Y * (W * O * M) := by
    rw [mul_sub, sub_mul, ← mul_assoc W F O, hl, mul_assoc W (O*F),
      mul_assoc O F, hr]
    simp only [mul_add, add_mul, mul_assoc]
    rw [← mul_assoc X O M, hx.eq]
    noncomm_ring
  rw [test, he, mul_sub, trace_sub, ← mul_assoc B _ Y, trace_mul_comm _ Y,
    ← mul_assoc Y B, hy.eq, mul_assoc B Y, sub_self]

variable {K : Type} [CommRing K]

lemma test_map (φ : R →+* K) (M W F O B : Matrix ι ι R) :
    φ (test M W F O B) = test (φ.mapMatrix M) (φ.mapMatrix W) (φ.mapMatrix F)
      (φ.mapMatrix O) (φ.mapMatrix B) := by
  unfold test
  rw [AddMonoidHom.map_trace]
  change trace (φ.mapMatrix _) = _
  simp only [map_mul, map_sub]

end Algebra

/-- The row and its inverse have coefficients in a ring admitting
specialization on the real axis. Only the two end variations may need
an extension of that ring, as in formal Laurent series at infinity. -/
def FormalSplit (M : ℝ → Matrix ι ι ℂ) (F O B : Matrix ι ι ℂ) : Prop :=
  ∃ (A K : Type) (_ : CommRing A) (_ : CommRing K) (φ : A →+* K)
    (σ : ℝ → A →+* ℂ) (U W D P Q : Matrix ι ι A),
    Function.Injective φ ∧
    (∀ u, (σ u).mapMatrix U = M u ∧ (σ u).mapMatrix W = (M u)ᴴ ∧
      (σ u).mapMatrix D = F ∧ (σ u).mapMatrix P = O ∧ (σ u).mapMatrix Q = B) ∧
    φ.mapMatrix W * φ.mapMatrix U = 1 ∧ φ.mapMatrix U * φ.mapMatrix W = 1 ∧
    Split (φ.mapMatrix U) (φ.mapMatrix D) (φ.mapMatrix P) (φ.mapMatrix Q)

def sweep (M O : Matrix ι ι ℂ) := Mᴴ * O * M

def Weak (M F O B : Matrix ι ι ℂ) : Prop :=
  trace (B * (adM F (sweep M O) - sweep M (adM F O))) = 0

theorem FormalSplit.weak {M : ℝ → Matrix ι ι ℂ} {F O B : Matrix ι ι ℂ}
    (h : FormalSplit M F O B) (u : ℝ) : Weak (M u) F O B := by
  obtain ⟨A,K,_,_,φ,σ,U,W,D,P,Q,hi,hs,hw,hu,h⟩ := h
  have hz : test U W D P Q = 0 := hi (by rw [map_zero, test_map, h.trace_zero hw hu])
  obtain ⟨hU,hW,hD,hP,hQ⟩ := hs u
  have hv := test_map (σ u) U W D P Q
  rw [hz, map_zero, hU, hW, hD, hP, hQ] at hv
  exact hv.symm

end Kpz.Yangian.Range.Row
