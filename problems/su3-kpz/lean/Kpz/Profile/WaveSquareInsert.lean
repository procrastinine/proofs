module

public import Kpz.Profile.WaveSquareComplement
public import Kpz.Profile.WaveSquareMixture

/-!
# Inserting an independent rotation on a complementary plane

For fixed orthonormal columns A and an orthonormal basis F of their
complement, a rotation on F leaves A unchanged. When inserted on the
right of an independent full Haar matrix it preserves the law of that
matrix. For the remaining column, conditioning on the full rotation
leaves a uniform unit vector on the complementary plane.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {n k l a D : ℕ} {A : Matrix (Fin n) (Fin k) ℂ}
  {F : Matrix (Fin n) (Fin l) ℂ}

structure Complementary (A : Matrix (Fin n) (Fin k) ℂ)
    (F : Matrix (Fin n) (Fin l) ℂ) : Prop where
  given : Aᴴ * A = 1
  extra : Fᴴ * F = 1
  ortho : Fᴴ * A = 0
  size : k+l=n

namespace Complementary

variable (h : Complementary A F) (R : Group l)

include h

lemma reverse : Aᴴ * F = 0 := by
  have he := congrArg Matrix.conjTranspose h.ortho
  rwa [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at he

lemma complete : A*Aᴴ + F*Fᴴ = 1 :=
  complement_identity h.given h.extra h.ortho h.size

def insert (h : Complementary A F) (R : Group l) : Group n := by
  let U := A*Aᴴ + F*R.val*Fᴴ
  have he : Uᴴ = A*Aᴴ + F*R.valᴴ*Fᴴ := by
    unfold U
    simp only [conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hA : Uᴴ*A = A := by
    rw [he,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,h.given,h.ortho,
      Matrix.mul_zero,Matrix.mul_one,add_zero]
  have hF : Uᴴ*F = F*R.valᴴ := by
    rw [he,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,h.reverse,h.extra,
      Matrix.mul_zero,Matrix.mul_one,zero_add]
  refine ⟨U,mem_unitaryGroup_iff'.mpr ?_⟩
  change Uᴴ * (A*Aᴴ + F*R.val*Fᴴ) = 1
  rw [mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hA,hF,
    Matrix.mul_assoc F R.valᴴ,unit,Matrix.mul_one,h.complete]

lemma fixes : (h.insert R).val * A = A := by
  change (A*Aᴴ + F*R.val*Fᴴ)*A = _
  rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,h.given,h.ortho,
    Matrix.mul_zero,Matrix.mul_one,add_zero]

lemma moves : (h.insert R).val * F = F*R.val := by
  change (A*Aᴴ + F*R.val*Fᴴ)*F = _
  rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,h.reverse,h.extra,
    Matrix.mul_zero,Matrix.mul_one,zero_add]

lemma continuous : Continuous h.insert := by
  apply continuous_induced_rng.mpr
  change Continuous (fun R : Group l => A*Aᴴ + F*R.val*Fᴴ)
  fun_prop

lemma coordinates {x : Fin n → ℂ} (ho : Aᴴ *ᵥ x = 0) :
    F *ᵥ Fᴴ *ᵥ x = x := by
  have he := congrArg (fun M => M *ᵥ x) h.complete
  simpa only [add_mulVec,← mulVec_mulVec,ho,mulVec_zero,zero_add,one_mulVec] using he

lemma plane {T : Matrix (Fin n) (Fin a) ℂ} (ht : Tᴴ * T = 1) (ho : Aᴴ * T = 0) :
    (Fᴴ * T)ᴴ * (Fᴴ * T) = 1 := by
  have he := congrArg (· * T) h.complete
  simp only [Matrix.add_mul,Matrix.mul_assoc,ho,Matrix.mul_zero,zero_add,Matrix.one_mul] at he
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,he,ht]

end Complementary

lemma vector (x : Fin l → ℂ) (hx : ∑ i, ‖x i‖^2 = 1) :
    UnitaryLaw (haar l) (fun R => R.val *ᵥ x) := by
  have hm : Measurable (fun R : Group l => R.val *ᵥ x) := by
    unfold mulVec dotProduct
    fun_prop
  refine ⟨hm,Filter.Eventually.of_forall (fun R => (isometry_norm (unit R) x).trans hx),?_⟩
  intro V hv
  let T : Group l := ⟨V,mem_unitaryGroup_iff'.mpr hv⟩
  simp only [mulVec_mulVec]
  change (haar l).map ((fun U : Group l => U.val *ᵥ x) ∘ (T * ·)) = _
  rw [← Measure.map_map hm (by fun_prop),map_mul_left_eq_self]

theorem average (J : Group l → Group n) (hj : Continuous J) {Z : Group n → ℝ}
    (hm : Measurable Z)
    (hβ : ∀ᵐ U ∂haar n, BetaLaw (haar l) (fun R => Z (U*J R)) a D) :
    BetaLaw (haar n) Z a D := by
  refine BetaLaw.average (Z:=fun U R => Z (U*J R)) hm
    (hm.comp ((continuous_fst.mul (hj.comp continuous_snd)).measurable)) (fun R => ?_) hβ
  change (haar n).map (Z ∘ (· * J R)) = _
  rw [← Measure.map_map hm (by fun_prop),map_mul_right_eq_self]

lemma ae_right (J : Group l → Group n) (hj : Continuous J) {P : Group n → Prop}
    (hm : MeasurableSet {U | P U}) (h : ∀ᵐ U ∂haar n, P U) :
    ∀ᵐ U ∂haar n, ∀ᵐ R ∂haar l, P (U*J R) := by
  have hc : Measurable (fun z : Group n × Group l => z.1 * J z.2) :=
    (continuous_fst.mul (hj.comp continuous_snd)).measurable
  apply (Measure.ae_ae_comm (p:=fun U R => P (U*J R)) (hc hm)).mpr
  filter_upwards with R
  exact (measurePreserving_mul_right (haar n) (J R)).quasiMeasurePreserving.ae h

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
