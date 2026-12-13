module

public import Squeezing.MixedFieldGauge

@[expose] public section

/-!
# An exact field return by permutation of the displacement rows

Permuting the rows preserves the projected Gaussian probability.
Composition with the inverse permutation therefore defines a free
field unitary, and its Heisenberg action on the dressing returns
each axial phase at the permuted row.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange MeasureTheory

variable {r N : ℕ}

def permuteRows (σ : Equiv.Perm (Fin r)) (u : Field r N) : Field r N := fun i => u (σ i)

theorem permuteRows_inverse (σ : Equiv.Perm (Fin r)) (u : Field r N) :
    permuteRows σ.symm (permuteRows σ u) = u := by
  funext i
  simp [permuteRows]

theorem permuteRows_relative (σ : Equiv.Perm (Fin r)) (u : Field r N) :
    permuteRows σ (relative u) = relative (permuteRows σ u) := by
  have hc : center (permuteRows σ u) = center u := by
    rw [center,center]
    exact congrArg (·/((r:ℝ)*N)) (Equiv.sum_comp σ (fun i => ∑ j, u i j))
  rw [relative,relative,hc]
  rfl

theorem field_preserving (σ : Equiv.Perm (Fin r)) (N : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (permuteRows σ) (fieldLaw r N ν) (fieldLaw r N ν) := by
  have he : (permuteRows (N:=N) σ) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin r => Row N) σ.symm) := by
    rw [MeasurableEquiv.coe_piCongrLeft]
    funext u i
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin r => Row N) σ.symm u (σ i)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ : Fin r => rowLaw N ν) σ.symm

theorem projected_preserving (σ : Equiv.Perm (Fin r)) (N : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (permuteRows σ) (projected r N ν) (projected r N ν) := by
  have ht := field_preserving σ N ν
  have hm := (relative_continuous r N).measurable
  refine ⟨ht.measurable,?_⟩
  rw [projected,Measure.map_map ht.measurable hm,
    show permuteRows σ ∘ (relative (r:=r) (N:=N)) = relative ∘ permuteRows σ from
      funext (permuteRows_relative σ),
    ←Measure.map_map hm ht.measurable,ht.map_eq]

def pullRows (σ : Equiv.Perm (Fin r)) (N : ℕ) : FieldL2 r N →ₗᵢ[ℂ] FieldL2 r N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (projected_preserving σ N vacuum)

theorem pullRows_apply (σ : Equiv.Perm (Fin r)) (f : FieldL2 r N) :
    ∀ᵐ u ∂projected r N vacuum, pullRows σ N f u = f (permuteRows σ u) :=
  Lp.coeFn_compMeasurePreserving _ (projected_preserving σ N vacuum)

theorem pullRows_inverse (σ : Equiv.Perm (Fin r)) (f : FieldL2 r N) :
    pullRows σ N (pullRows σ.symm N f) = f := by
  apply Lp.ext
  filter_upwards [pullRows_apply σ (pullRows σ.symm N f),
    (projected_preserving σ N vacuum).quasiMeasurePreserving.ae
      (pullRows_apply σ.symm f)] with u hu hv
  rw [hu,hv,permuteRows_inverse]

def fieldPermutation (σ : Equiv.Perm (Fin r)) (N : ℕ) : FieldL2 r N ≃ₗᵢ[ℂ] FieldL2 r N where
  toFun := pullRows σ.symm N
  invFun := pullRows σ N
  left_inv := pullRows_inverse σ
  right_inv := pullRows_inverse σ.symm
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := (pullRows σ.symm N).norm_map

theorem permutation_return (σ : Equiv.Perm (Fin r)) (N : ℕ) (i : Fin r) (g : ℝ) :
    Return LinearIsometry.id (fieldGauge i g)
      (fieldPermutation σ N) (fieldVacuum r N) i (σ i) g := by
  constructor
  · intro x
    filter_upwards [fieldGauge_apply i g x (fieldVacuum r N),fieldVacuum_apply r N] with u hu hv
    change fieldGauge i g x (fieldVacuum r N) u = _
    rw [hu,hv,mul_one]
  · intro x w
    let f := pullRows σ.symm N w
    have hf : ∀ᵐ u ∂projected r N vacuum, f (permuteRows σ u) = w u := by
      have he := pullRows_apply σ f
      rw [show pullRows σ N f = w from pullRows_inverse _ _] at he
      exact he.mono fun _ h => h.symm
    change ∀ᵐ u ∂projected r N vacuum, pullRows σ N ((fieldGauge i g x).symm f) u =
      phase (-g) (u (σ i)) x * w u
    filter_upwards [pullRows_apply σ ((fieldGauge i g x).symm f),
      (projected_preserving σ N vacuum).quasiMeasurePreserving.ae
        (fieldGauge_inverse i g x f),hf] with u hu hv hw
    rw [hu,hv,hw]
    rfl

end Squeezing.Mixed
