import Kpz.Profile.WaveUniformFlagLine
import Kpz.Profile.WaveSquareSynthesis
import Kpz.Profile.WaveSquareHaar

/-!
# Transport of orthonormal flags
-/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n l r : ℕ} {A B : Operator n} {U V : Group n}

def advance (A : Operator n) (U : Group n) : Group n :=
  if h : A.det ≠ 0 then
    ⟨QR.orth (A*U.val),mem_unitaryGroup_iff'.mpr
      (QR.iso (QR.square (det_mul_ne h (unit_det (unit U)))))⟩
  else U

lemma advance_val (h : A.det ≠ 0) (U : Group n) :
    (advance A U).val = QR.orth (A*U.val) := by
  rw [advance,dite_eq_left h]

lemma advance_tri (h : A.det ≠ 0) (U : Group n) :
    ((advance A U).valᴴ*A*U.val).BlockTriangular id := by
  rw [advance_val h,Matrix.mul_assoc]
  exact QR.tri (QR.square (det_mul_ne h (unit_det (unit U))))

lemma measurable_advance {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Operator n}
    {G : Ω → Group n} (hF : ∀ i j, Measurable (fun x => F x i j)) (hG : Measurable G) :
    Measurable (fun x => advance (F x) (G x)) := by
  let : MeasurableSpace (Operator n) := borel _
  have : BorelSpace (Operator n) := ⟨rfl⟩
  have hf := QR.measurable_of_entries (f := F) hF
  have hg : Measurable (fun x => (G x).val) := continuous_subtype_val.measurable.comp hG
  let f := fun U : Group n => U.val
  have hc : Continuous f := continuous_subtype_val
  apply (hc.isClosedEmbedding Subtype.val_injective).measurableEmbedding.measurable_comp_iff.mp
  have h := (QR.measurable n n).comp (hf.mul hg)
  have hd : MeasurableSet {x | (F x).det ≠ 0} :=
    ((measurableSet_singleton (0 : ℂ)).preimage
      ((continuous_id.matrix_det).measurable.comp hf)).compl
  have he : f ∘ (fun x => advance (F x) (G x)) =
      (fun x => if (F x).det ≠ 0 then QR.orth (F x * (G x).val) else (G x).val) := by
    ext x : 1
    by_cases hx : (F x).det ≠ 0 <;> simp [advance,f,hx]
  rw [he]
  exact h.ite hd hg

lemma advance_rotate (h : A.det ≠ 0) (U V : Group n) :
    advance (V.val * A * V.valᴴ) (V*U) = V * advance A U := by
  apply Subtype.ext
  rw [advance_val (det_mul_ne (det_mul_ne (unit_det (unit V)) h) (unit_det_adjoint (unit V))),
    Submonoid.coe_mul,Submonoid.coe_mul,advance_val h,Matrix.mul_assoc,← Matrix.mul_assoc V.valᴴ,
    unit V,Matrix.one_mul,Matrix.mul_assoc,QR.left _ (unit V)]

lemma reverse_tri (h : (V.valᴴ * A * U.val).BlockTriangular id) :
    (U.valᴴ * A⁻¹ * V.val).BlockTriangular id := by
  have h' := upper_inverse h
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv (unit U),
    Matrix.inv_eq_right_inv (unit V),← Matrix.mul_assoc] at h'
  exact h'

def layer (U : Group n) (hl : l ≤ n) (hr : r ≤ n) := screen U.val hr - screen U.val hl

lemma advance_mul_screen (ha : A.det ≠ 0) (hb : B.det ≠ 0) (U : Group n) (hr : r ≤ n) :
    screen (advance (A*B) U).val hr = screen (advance A (advance B U)).val hr := by
  let V := advance (A*B) U
  let W := advance A (advance B U)
  have ht : (V.valᴴ*A*(advance B U).val).BlockTriangular id := by
    rw [show V.val = _ from advance_val (det_mul_ne ha hb) U,advance_val hb,Matrix.mul_assoc A]
    exact QR.transport_upper (det_mul_ne ha (det_mul_ne hb (unit_det (unit U))))
  have hu : (W.valᴴ*A*(advance B U).val).BlockTriangular id :=
    advance_tri ha _
  have hv : (W.valᴴ * (1:Operator n) * V.val).BlockTriangular id := by
    have hh := hu.mul (reverse_tri ht)
    rw [Matrix.mul_assoc _ (advance B U).val,← Matrix.mul_assoc (advance B U).val,
      ← Matrix.mul_assoc (advance B U).val,mul_eq_one_comm.mp (unit _),Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc W.valᴴ,Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha)] at hh
    exact hh
  have hw := reverse_tri hv
  rw [inv_one] at hw
  have he := screen_move (unit W) hv hr
  have he' := congrArg Matrix.conjTranspose (screen_move (unit V) hw hr)
  have hV : (screen V.val hr)ᴴ = screen V.val hr := (screen_star (unit V) hr).isSelfAdjoint
  have hW : (screen W.val hr)ᴴ = screen W.val hr := (screen_star (unit W) hr).isSelfAdjoint
  simp only [Matrix.one_mul,conjTranspose_mul,hV,hW] at he he'
  exact he.symm.trans he'

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
