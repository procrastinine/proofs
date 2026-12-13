module

public import Kpz.Profile.WaveUniformGroups
public import Kpz.Profile.WaveUniformEndpoints
public import Kpz.Profile.WaveSquareBeta

/-!
# Endpoints from marginal projection laws

For a projected frame with j deleted columns, the residual squared
length of a single column is the reciprocal of the corresponding
inverse Gram entry. A beta law with first shape j+1 suffices. The
laws may vary across columns and blocks, and no independence of
these residual lengths is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Matrix Set
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular.Groups

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n t : ℕ}
  {P : Groups n t} {A : Ξ → SquareMatrix n}

structure ProjectionLaw (P : Groups n t) (ν : Measure Ξ) (A : Ξ → SquareMatrix n)
    (B : ∀ b, Ξ → SquareMatrix (P.width b)) : Prop where
  projection : ∀ᵐ ξ ∂ν, ∀ b, Projection (A ξ * P.embed b) (B b ξ)
  distance : ∀ b j, j < P.width b → ∀ i, ∃ D : ℕ, D ≤ n ∧
    Square.BetaLaw ν (fun ξ => (inverseEntry (B b ξ) j i)⁻¹) (j+1) D

def allLengths (P : Groups n t) (A : Ξ → SquareMatrix n) (p : Ξ × Fin n) :=
  P.ordered (A p.1) p.2

def distances (P : Groups n t) (B : ∀ b, Ξ → SquareMatrix (P.width b)) (p : Ξ × Fin n) :=
  P.assemble (fun b => inverseEntry (B b p.1) 0) p.2

variable {B : ∀ b, Ξ → SquareMatrix (P.width b)}

omit [MeasurableSpace Ξ] in
lemma allLengths_slot (ξ : Ξ) (b : Fin t) (i : Fin (P.width b)) :
    P.allLengths A (ξ,P.slot b i) = lengths (A ξ * P.embed b) i :=
  P.ordered_slot _ _ _

omit [MeasurableSpace Ξ] in
lemma distances_slot (ξ : Ξ) (b : Fin t) (i : Fin (P.width b)) :
    P.distances B (ξ,P.slot b i) = inverseEntry (B b ξ) 0 i :=
  P.assemble_slot _ _ _

lemma allLengths_measurable (P : Groups n t) (hm : ∀ i j, Measurable (fun ξ => A ξ i j)) :
    Measurable (P.allLengths A) := by
  apply measurable_from_prod_countable_left
  intro i
  obtain ⟨b,j,rfl⟩ : ∃ b j, P.slot b j = i := ⟨_,P.slot_cover i⟩
  simp only [allLengths_slot]
  apply lengths_measurable
  intro i j
  simp only [P.embed_mul,submatrix_apply,id_eq]
  exact hm _ _

lemma allLengths_largest (P : Groups n t) (ν : Measure Ξ) (A : Ξ → SquareMatrix n) :
    P.Largest ν (P.allLengths A) := by
  refine .of_forall fun ξ b i hi => ?_
  obtain ⟨j,hj⟩ := (P.places b).surjective ⟨i,hi⟩
  have he : P.slot b j = i := congrArg Subtype.val hj
  rw [← he,← P.slot_first b,allLengths_slot,allLengths_slot]
  exact lengths_sorted _ (Fin.le_def.mpr (Nat.zero_le _))

namespace ProjectionLaw

variable (h : ProjectionLaw P ν A B)
include h

lemma measurable : Measurable (P.distances B) := by
  apply measurable_from_prod_countable_left
  intro i
  obtain ⟨b,j,rfl⟩ : ∃ b j, P.slot b j = i := ⟨_,P.slot_cover i⟩
  obtain ⟨D,_,hD⟩ := h.distance b 0 (P.width_pos b) j
  have hh : Measurable (fun ξ => ((inverseEntry (B b ξ) 0 j)⁻¹)⁻¹) := hD.measurable.inv
  simpa only [distances_slot,inv_inv] using hh

omit h [MeasurableSpace Ξ] in
lemma peak (ξ : Ξ) (he : ∀ b, Projection (A ξ * P.embed b) (B b ξ)) (b : Fin t) :
    P.allLengths A (ξ,P.peak b)^2 ≤ ∑ i ∈ P.block b, P.distances B (ξ,i) := by
  rw [← P.slot_first b,allLengths_slot,P.slot_sum]
  simp only [distances_slot]
  refine le_trans ?_ (he b).square.le
  exact Finset.single_le_sum (f := fun i => lengths (A ξ * P.embed b) i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

lemma tail (i : Fin n) (u : ℝ) (hu : 1 ≤ u) :
    ν {ξ | u < P.distances B (ξ,i)} ≤ ENNReal.ofReal (n/u) := by
  obtain ⟨b,j,rfl⟩ : ∃ b j, P.slot b j = i := ⟨_,P.slot_cover i⟩
  obtain ⟨D,hD,hz⟩ := h.distance b 0 (P.width_pos b) j
  have hh := hz.tail hu
  simp only [distances_slot,inv_inv] at hh ⊢
  exact hh.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (by exact_mod_cast hD) (by linarith only [hu])))

variable [IsProbabilityMeasure ν]

lemma deletion : P.Deletion ν (P.allLengths A) := by
  intro b j hj hj'
  let Z := fun i ξ => inverseEntry (B b ξ) j i
  have hi (i : Fin (P.width b-j)) : Integrable (Z i) ν ∧ (∫ ξ, Z i ξ ∂ν) ≤ (n:ℝ)/j := by
    obtain ⟨D,hD,hz⟩ := h.distance b j hj' i
    have hh := hz.inverse hj
    simp only [inv_inv] at hh
    exact ⟨hh.1,hh.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hD) (by positivity))⟩
  refine ⟨fun ξ => ∑ i, Z i ξ,integrable_finsetSum _ (fun i _ => (hi i).1),?_,?_⟩
  · rw [integral_finsetSum _ (fun i _ => (hi i).1)]
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => (hi i).2)).trans ?_
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le (P.width b) j)) (by positivity : 0 ≤ (n:ℝ)/j)).trans_eq ?_
    ring
  filter_upwards [h.projection] with ξ hξ
  refine ⟨Finset.sum_nonneg fun _ _ => (hξ b).nonneg _ _,fun u hu => ?_⟩
  rw [P.slot_sum]
  simp only [allLengths_slot]
  exact (hξ b).delete hj'.le hu

omit [IsProbabilityMeasure ν] in
lemma positive : ∀ᵐ ξ ∂ν, ∀ i, 0 ≤ P.distances B (ξ,i) := by
  filter_upwards [h.projection] with ξ hξ
  intro i
  obtain ⟨b,j,rfl⟩ : ∃ b j, P.slot b j = i := ⟨_,P.slot_cover i⟩
  rw [distances_slot]
  exact (hξ b).nonneg _ _

theorem restricted {m : ℝ} (ht : (t:ℝ) ≤ m)
    (hm : ∀ i j, Measurable (fun ξ => A ξ i j)) : Restricted ν A m := by
  refine ⟨t,P,P.allLengths A,P.distances B,ht,P.allLengths_measurable hm,h.measurable,
    P.allLengths_largest _ _,h.deletion,h.tail,?_⟩
  filter_upwards [h.projection,h.positive] with ξ hξ h₀
  exact ⟨h₀,peak (B := B) (A := A) ξ hξ,P.ordered_basis (A ξ)⟩

end ProjectionLaw

end Kpz.Profile.UniformColour.Certificate.Angular.Groups
