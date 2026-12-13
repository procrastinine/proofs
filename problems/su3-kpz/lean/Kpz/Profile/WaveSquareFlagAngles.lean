import Kpz.Profile.WaveSquareFullRanks

/-!
# Angle laws for two Haar flags

Conjugation by the first frame reduces both flags to a fixed coordinate
flag and a Haar rotation of a second coordinate flag. The projection
onto a quotient and its inverse therefore have the angular laws of a
single interval. The product of two interval projections is read in
their common ambient space.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n m a b j l r : ℕ} {w : ℝ}


private def rotated (U : Group n) (A : Operator n) := U.val * A * U.valᴴ

private lemma rotated_norm (U : Group n) (A : Operator n) :
    ‖rotated U A‖ = ‖A‖ := frame_norm (unit U) (unit U) A

private lemma rotated_mul (U : Group n) (A B : Operator n) :
    rotated U A * rotated U B = rotated U (A*B) := by
  unfold rotated
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.valᴴ,unit,Matrix.one_mul]

private lemma rotated_sub (U : Group n) (A B : Operator n) :
    rotated U A - rotated U B = rotated U (A-B) := by
  rw [rotated,rotated,rotated,Matrix.mul_sub,Matrix.sub_mul]

private lemma rotated_inverse (U : Group n) (A B : Operator n) :
    inverseOn (rotated U A) (rotated U B) = rotated U (inverseOn A B) := by
  have h : rotated U 1 = 1 := by
    rw [rotated,Matrix.mul_one]
    exact U.property.2
  have ht : extend (rotated U A) (rotated U B) = rotated U (extend A B) := by
    have hh : rotated U A - 1 = rotated U (A-1) := by rw [←rotated_sub,h]
    rw [extend,hh,rotated_mul,rotated_mul,extend,
      show rotated U (1+B*(A-1)*B) = rotated U 1 + rotated U (B*(A-1)*B) from by
        simp only [rotated,Matrix.mul_add,Matrix.add_mul],h]
  have hv (C : Operator n) : (rotated U C)⁻¹ = rotated U C⁻¹ := by
    rw [rotated,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
      Matrix.inv_eq_left_inv (unit U),Matrix.inv_eq_right_inv (unit U),rotated,
      Matrix.mul_assoc]
  rw [inverseOn,ht,hv,rotated_mul,rotated_mul]
  rfl

private lemma rotated_window (U : Group n) (X : Matrix (Fin n) (Fin r) ℂ)
    (Y : Matrix (Fin n) (Fin j) ℂ) :
    window (U.val*X) (U.val*Y) = rotated U (window X Y) := by
  rw [window,conjTranspose_mul,Matrix.mul_assoc Xᴴ,
    ← Matrix.mul_assoc U.valᴴ,unit,Matrix.one_mul,window,rotated]
  simp only [Matrix.mul_assoc]

private lemma relative_window (U V : Group n) (hr : r ≤ n) (hj : j ≤ n) :
    window (columns U.val hr) (columns V.val hj) =
      rotated U (interval (frame hr) (frame hj) (U⁻¹ * V)) := by
  rw [interval,←rotated_window,← Matrix.mul_assoc,
    show U.val * (U⁻¹ * V).val = V.val by
      change U.val * (U.valᴴ * V.val) = _
      rw [←Matrix.mul_assoc,mul_eq_one_comm.mp (unit U),Matrix.one_mul],
    columns_eq,columns_eq]

private lemma relative_layer (U : Group n) (hl : l ≤ n) (hr : r ≤ n) :
    layer U hl hr = rotated U (layer 1 hl hr) := by
  have hs {k : ℕ} (hk : k ≤ n) :
      screen U.val hk = rotated U (screen (1 : Group n).val hk) := by
    change plane (columns U.val hk) = rotated U (plane (columns (1:Group n).val hk))
    rw [columns_eq,columns_eq,show (1:Group n).val = (1 : Operator n) from rfl,
      Matrix.one_mul,plane_rotate]
    rfl
  rw [layer,hs,hs,rotated_sub,layer]

private lemma nested_frame (hl : l ≤ n) (hr : r ≤ n) (h : l ≤ r) :
    plane (frame hr)*frame hl = frame hl := by
  have he := columns_nested (1 : Group n) hl hr h
  rwa [columns_eq,columns_eq,show (1:Group n).val = (1 : Operator n) from rfl,
    Matrix.one_mul,Matrix.one_mul] at he

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → Group n}

namespace HaarPair

lemma relative_law (h : HaarPair μ U V) (g : Ω → ℝ) {f : Group n → ℝ}
    (hf : Measurable f) (he : ∀ x, g x = f ((U x)⁻¹ * V x)) :
    IdentDistrib g f μ (haar n) := by
  rw [show g = f ∘ fun x => (U x)⁻¹ * V x from funext he]
  exact ⟨(hf.comp h.relative.measurable).aemeasurable,hf.aemeasurable,by
    rw [← Measure.map_map hf h.relative.measurable,h.relative.map_eq]⟩

lemma prefix_inverse (h : HaarPair μ U V) (hr : r ≤ n) (hj : j ≤ n) :
    IdentDistrib (fun x => ‖inverseOn (screen (U x).val hr) (screen (V x).val hj)‖)
      (angle hr hj (fun A => ‖dual A‖)) μ (haar n) := by
  apply h.relative_law _ (measurable_angle hr hj measurable_dual_entry)
  intro x
  rw [← show plane (columns (U x).val hr) = screen (U x).val hr from rfl,
    ← show plane (columns (V x).val hj) = screen (V x).val hj from rfl,
    inverse_norm (columns_iso (unit _) _) (columns_iso (unit _) _),overlap_prefix]
  rfl

lemma pair (h : HaarPair μ U V) {k : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hj : j ≤ n) (hk : k ≤ n)
    (hja : j ≤ a) (hkb : k ≤ b) (hab : a ≤ b) (hjk : j ≤ k) :
    IdentDistrib (fun x => ‖window (columns (U x).val ha) (columns (V x).val hj) *
                           window (columns (U x).val hb) (columns (V x).val hk)‖)
      (angle (show a-j ≤ b-j by omega) (show b-k ≤ b-j by omega) (fun A => ‖A‖))
      μ (haar (b-j)) := by
  have hp := pair_angle (frame_iso ha) (frame_iso hb) (frame_iso hj) (frame_iso hk)
    (nested_frame ha hb hab) (nested_frame hj hk hjk) hja hkb hab hjk
  refine IdentDistrib.trans (h.relative_law _
    (((interval_measurable _ _).mul (interval_measurable _ _)).norm) ?_) hp
  intro x
  rw [relative_window,relative_window,rotated_mul,rotated_norm]

lemma direct (h : HaarPair μ U V) (hl : l ≤ n) (hr : r ≤ n) (hj : j ≤ n)
    (hlr : l ≤ r) (hjr : j ≤ r) :
    IdentDistrib (fun x => ‖layer (U x) hl hr *
      window (columns (U x).val hr) (columns (V x).val hj)‖)
      (angle (Nat.sub_le r l) (Nat.sub_le r j) (fun A => ‖A‖)) μ (haar r) := by
  obtain ⟨X,hx,hx',hs⟩ := layer_frame (1:Group n) hl hr hlr
  change plane (columns (1:Group n).val hr) * X = X at hs
  rw [columns_eq,show (1:Group n).val = (1 : Operator n) from rfl,Matrix.one_mul] at hs
  have hp := quotient_direct (frame_iso hr) (frame_iso hj) hjr hx hs (Nat.sub_le r l)
  refine IdentDistrib.trans (h.relative_law _
    (((Coefficients.const _).mul (interval_measurable _ _)).norm) ?_) hp
  intro x
  rw [relative_layer,relative_window,rotated_mul,rotated_norm,hx']

lemma inverse (h : HaarPair μ U V) (hl : l ≤ n) (hr : r ≤ n) (hj : j ≤ n)
    (hlr : l ≤ r) (hjr : j ≤ r) :
    IdentDistrib (fun x => ‖inverseOn (layer (U x) hl hr)
      (window (columns (U x).val hr) (columns (V x).val hj))‖)
      (angle (Nat.sub_le r l) (Nat.sub_le r j) (fun A => ‖dual A‖)) μ (haar r) := by
  obtain ⟨X,hx,hx',hs⟩ := layer_frame (1:Group n) hl hr hlr
  change plane (columns (1:Group n).val hr) * X = X at hs
  rw [columns_eq,show (1:Group n).val = (1 : Operator n) from rfl,Matrix.one_mul] at hs
  have hp := quotient_inverse (frame_iso hr) (frame_iso hj) hjr hx hs (Nat.sub_le r l)
  refine IdentDistrib.trans (h.relative_law _
    (((Coefficients.const _).inverseOn (interval_measurable _ _)).norm) ?_) hp
  intro x
  rw [relative_layer,relative_window,rotated_inverse,rotated_norm,hx']

end HaarPair

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
