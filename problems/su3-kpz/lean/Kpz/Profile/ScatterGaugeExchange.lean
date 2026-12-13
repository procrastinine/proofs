import Kpz.Profile.ScatterGaugeHomogeneous

/-!
# Möbius covariance of a finite scattering diagram

Comparison of the leading terms cancels the output rotation. The
remaining identity is an equality of ordered products of standard
Lax factors. The uniqueness theorem for such products identifies
the transformed output word.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix
namespace Kpz.Profile.Gauge
open Scatter

variable {d ι : Type} [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq ι]
  (a : ι → RowLabel)

lemma batch_leading (L : List ι) (s : ℝ) (p : ι → Plane d) :
    ∃ c : ℂ, c ≠ 0 ∧ batch a L p 1 s = c • (productU a L s p).val := by
  induction L with
  | nil => exact ⟨1,one_ne_zero,(one_smul ℂ (1 : Matrix d d ℂ)).symm⟩
  | cons i L ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨second (a i) s * c,mul_ne_zero (second_ne _ _) hc,?_⟩
    rw [batch_cons,he,← rotor_pencil,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rfl

lemma batch_cancel (L : List ι) (s : ℝ) (p : ι → Plane d) {A B : Matrix d d ℂ}
    (h : batch a L p 1 s * A = batch a L p 1 s * B) : A = B := by
  obtain ⟨c,hc,he⟩ := batch_leading a L s p
  rw [he,Matrix.smul_mul,Matrix.smul_mul] at h
  have h₁ := smul_right_injective _ hc h
  have hu : (productU a L s p).valᴴ * (productU a L s p).val = 1 :=
    UnitaryGroup.star_mul_self _
  have h₂ := congrArg (fun X => (productU a L s p).valᴴ * X) h₁
  simp only [← Matrix.mul_assoc,hu,Matrix.one_mul] at h₂
  exact h₂

lemma batch_push (i : ι) (L : List ι) (s : ℝ) (p : ι → Plane d) (z : ℂ) :
    batch a L p 1 s * (moved (a i) s).factor (twist a (i::L) s p i).val z =
      (moved (a i) s).factor (p i).val z * batch a L p 1 s := by
  obtain ⟨c,_,he⟩ := batch_leading a L s p
  rw [he,Matrix.smul_mul,Matrix.mul_smul,twist,after,ite_eq_left rfl,twist_factor]

theorem batch_move {L : List ι} (hl : L.Nodup) (s : ℝ) (p : ι → Plane d) (z : ℂ) :
    batch a L p 1 s * product (fun i => moved (a i) s) L (twist a L s p) z =
      batch a L p z (1+s*z) := by
  induction L with
  | nil => rw [product_nil,Matrix.mul_one];rfl
  | cons i L ih =>
    have hi := (List.nodup_cons.mp hl).1
    have he : product (fun j => moved (a j) s) L (twist a (i::L) s p) z =
        product (fun j => moved (a j) s) L (twist a L s p) z :=
      product_congr _ (fun j hj => twist_cons a (show j ≠ i from fun e => hi (e ▸ hj)) L s p) z
    rw [batch_cons,batch_cons,product_cons,he,Matrix.mul_assoc,← Matrix.mul_assoc
      (batch a L p 1 s),batch_push,Matrix.mul_assoc _ (batch a L p 1 s),ih hl.of_cons,
      ← Matrix.mul_assoc,moved_pencil]

variable {a} {L M : List ι} {T V : (ι → Plane d) → ι → Plane d}

lemma exchange_product (hl : L.Nodup) (h : Reorders a L M T) (s : ℝ) (p : ι → Plane d)
    (z : ℂ) : product (fun i => moved (a i) s) M (twist a M s (T p)) z =
      product (fun i => moved (a i) s) L (twist a L s p) z := by
  apply batch_cancel a M s (T p)
  rw [batch_move _ (h.perm.nodup_iff.mp hl),batch_reorder h,batch_reorder h,
    batch_move a hl]

lemma twist_absent (a : ι → RowLabel) {i : ι} (hi : i ∉ L) (s : ℝ) (p : ι → Plane d) :
    twist a L s p i = p i := by
  rw [twist,after_absent _ hi,productU_nil,inv_one]
  apply Subtype.ext
  change (1 : Matrix d d ℂ) * (p i).val * (1 : Matrix d d ℂ)ᴴ = _
  rw [conjTranspose_one,Matrix.mul_one,Matrix.one_mul]

theorem exchange_twist (hl : L.Nodup) (h : Reorders a L M T) {s : ℝ}
    (hs : Separated (fun i => moved (a i) s) L)
    (hv : Reorders (fun i => moved (a i) s) L M V) (p : ι → Plane d) :
    twist a M s (T p) = V (twist a L s p) := by
  funext i
  by_cases hi : i ∈ L
  · refine product_unique _ (hs.perm h.perm) ?_ i (h.perm.mem_iff.mp hi)
    intro j _
    rw [exchange_product hl h,hv.factors]
  · rw [hv.fixed _ _ hi,twist_absent _ hi,twist_absent _ (fun e => hi (h.perm.mem_iff.mpr e)),
      h.fixed _ _ hi]

end Kpz.Profile.Gauge
