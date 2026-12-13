module

public import Kpz.Profile.WaveSquareUnitary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Projection onto an arbitrary fixed plane

Complete the columns of the isometry to an orthonormal basis.
The squared length of the projection is then a coordinate mass
after a fixed unitary change of variables.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix
open scoped InnerProductSpace

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D a : ℕ} {X : Ω → Fin D → ℂ}

lemma columns_orthonormal {V : Matrix (Fin D) (Fin a) ℂ} :
    Vᴴ * V = 1 ↔ Orthonormal ℂ (fun i => WithLp.toLp 2 (V.col i)) := by
  rw [orthonormal_iff_ite,← Matrix.ext_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [Matrix.mul_apply,Matrix.one_apply,EuclideanSpace.inner_toLp_toLp,dotProduct_comm]
  simp [dotProduct,Matrix.col]

lemma isometry_extension (V : Matrix (Fin D) (Fin a) ℂ) (hv : Vᴴ*V=1) :
    ∃ (U : Matrix (Fin D) (Fin D) ℂ) (e : Fin a ↪ Fin D),
      Uᴴ*U=1 ∧ ∀ i j, U i (e j) = V i j := by
  classical
  let v : Fin a → EuclideanSpace ℂ (Fin D) := fun i => WithLp.toLp 2 (V.col i)
  have ho : Orthonormal ℂ v := columns_orthonormal.mp hv
  obtain ⟨s,b,hs,hb⟩ := ho.toSubtypeRange.exists_orthonormalBasis_extension
  let e : Fin a ↪ s := ⟨fun i => ⟨v i,hs ⟨i,rfl⟩⟩,
    fun _ _ h => ho.linearIndependent.injective (congrArg Subtype.val h)⟩
  let b' : s ≃ Fin D := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis b.toBasis,finrank_euclideanSpace])
  let U : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j => b (b'.symm j) i
  refine ⟨U,e.trans b'.toEmbedding,columns_orthonormal.mpr ?_,?_⟩
  · exact b.orthonormal.comp b'.symm b'.symm.injective
  intro i j
  change b (b'.symm (b' (e j))) i = V i j
  rw [b'.symm_apply_apply,hb]
  rfl

omit [IsProbabilityMeasure μ] in
lemma UnitaryLaw.transform (h : UnitaryLaw μ X) {U : Matrix (Fin D) (Fin D) ℂ}
    (hu : Uᴴ * U = 1) : UnitaryLaw μ (fun ω => U *ᵥ X ω) := by
  have hm := h.measurable
  have hm' : Measurable (fun ω => U *ᵥ X ω) := by
    unfold mulVec dotProduct
    fun_prop
  refine ⟨hm',?_,?_⟩
  · have hs : MeasurableSet {x : Fin D → ℂ | ∑ i, ‖x i‖^2 = 1} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    rw [← ae_map_iff hm'.aemeasurable hs,h.rotate U hu,ae_map_iff hm.aemeasurable hs]
    exact h.unit
  intro T ht
  have he : (T * U)ᴴ * (T * U) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,ht,Matrix.one_mul,hu]
  simp only [mulVec_mulVec,h.rotate _ he,h.rotate _ hu]

theorem BetaLaw.of_isometry (h : UnitaryLaw μ X)
    (V : Matrix (Fin D) (Fin a) ℂ) (hv : Vᴴ * V = 1) (ha : 0 < a) :
    BetaLaw μ (fun ω => ∑ i, ‖(Vᴴ *ᵥ X ω) i‖^2) a D := by
  obtain ⟨U,e,hu,he⟩ := isometry_extension V hv
  have ht : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm,hu]
  let s := Finset.univ.map e
  have hs : s.card = a := by simp [s]
  have hβ := of_unitary (h.transform ht) s (hs ▸ ha)
  rw [hs] at hβ
  have hz (ω : Ω) (i : Fin a) : (Uᴴ *ᵥ X ω) (e i) = (Vᴴ *ᵥ X ω) i := by
    simp only [mulVec,dotProduct,conjTranspose_apply,he]
  simpa only [s,Finset.sum_map,hz] using hβ

end Kpz.Profile.UniformColour.Certificate.Square
