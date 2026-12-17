import Kpz.YangianCorrected.CentredUnitary

/-!
# Compression of a formal product

A compression multiplies two operators with the orthogonal
projection between them. The same identity holds coefficient
by coefficient, including for noncommutative products.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}

variable {D : Type*} [Ring D] [Algebra ℂ D]

def compress (κ : B →ₗ[ℂ] D) (M : PowerSeries B) :=
  PowerSeries.mk (fun n => κ (coeff n M))

structure Corner (κ : B →ₗ[ℂ] D) (E : B) : Prop where
  one : κ 1 = 1
  left : ∀ x, κ (E*x) = κ x
  right : ∀ x, κ (x*E) = κ x
  middle : ∀ x y, κ (x*E*y) = κ x * κ y

variable {κ : B →ₗ[ℂ] D} {E : B}

namespace Corner

variable (h : Corner κ E)
include h

lemma base : compress κ (C E) = 1 := by
  have he : κ E = 1 := by simpa using (h.left 1).trans h.one
  ext n
  simp [compress,coeff_C,coeff_one,apply_ite κ,he]

lemma pre (U : PowerSeries B) :
    compress κ (C E * U) = compress κ U := by
  ext n
  rw [compress,compress,coeff_mk,coeff_mk,coeff_C_mul,h.left]

lemma post (U : PowerSeries B) :
    compress κ (U * C E) = compress κ U := by
  ext n
  rw [compress,compress,coeff_mk,coeff_mk,coeff_mul_C,h.right]

lemma inner (U V : PowerSeries B) :
    compress κ (U * C E * V) = compress κ U * compress κ V := by
  ext n
  rw [compress,coeff_mk,coeff_mul,coeff_mul]
  simp only [compress,coeff_mk,map_sum,coeff_mul_C,h.middle]

lemma closed (U V : PowerSeries B) (hv : C E * (V * C E) = V * C E) :
    compress κ (U * V) = compress κ U * compress κ V := by
  rw [← h.post,mul_assoc,← hv,← mul_assoc,← mul_assoc,h.post,h.inner]

end Corner

theorem compress_reflected [StarRing B] [StarRing D] (hs : ∀ x, κ (star x) = star (κ x))
    (U : PowerSeries B) :
    compress κ (Jet.reflected U) = Jet.reflected (compress κ U) := by
  ext n
  simp only [compress,Jet.reflected,coeff_mk,hs]

theorem Slots.unitary [StarRing A] [StarModule ℂ A] [StarRing B] [StarRing D]
    {R : Slots A B s} (h : R.Projects E) (he : star E = E) (hr : R.Compatible)
    (hm : Solution q j M) (hc : Compact q j) (hs : 0 < s)
    (hk : Corner κ E) (ha : ∀ x, κ (star x) = star (κ x)) :
    Jet.reflected (compress κ (R.whole M)) * compress κ (R.whole M) = 1 := by
  have ht := congrArg (compress κ) (h.unitary he hr hm hc hs)
  rw [hk.base,hk.post,mul_assoc,hk.pre,hk.closed _ _ (h.fixes hm hs),
    compress_reflected ha] at ht
  exact ht

end Kpz.Yangian.Corrected.Symmetric
