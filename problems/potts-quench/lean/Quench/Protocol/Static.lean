module

public import Quench.Protocol.HeatProgram

/-!
# Static fields and heat gaps

The sign convention in a source is opposite to the perturbation
of the Hamiltonian. Constant real controls therefore reproduce
the Gibbs partition ratio. Applying the formula to arbitrary
multiples of each control gives the field estimates needed for
the variational argument.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory
open scoped InnerProductSpace

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {P : ℝ → H →ₗ[ℂ] H}
    {D T : H →ₗ[ℂ] H} {a b C R : ℝ}

theorem heatedEvolution_free (ρ : Density H) (t : ℝ) :
    heatedEvolution ρ LinearMap.IsSymmetric.zero t = ρ.heat t := by
  ext y
  apply ext_inner_left ℂ
  intro x
  have hd (s : ℝ) := heat_pair_deriv ρ LinearMap.IsSymmetric.zero 0 t s x y
  simp only [neg_zero,LinearMap.zero_apply,map_zero,inner_zero_right] at hd
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hd s) (intervalIntegrable_const (c := (0:ℂ)))
  simpa [State.heat_zero,heatedEvolution_zero,sub_eq_zero] using he.symm

theorem Program.free (h : Program ρ P a D) (hab : a ≤ b)
    (hp : ∀ s ∈ Ioo a b, P s = 0) :
    Program ρ P b (ρ.heat (↑(b-a) : ℂ) * D) := by
  rw [← heatedEvolution_free]
  exact h.step hab LinearMap.IsSymmetric.zero (fun s hs => by rw [hp s hs,neg_zero])

variable [Fintype κ] {X : κ → H →ₗ[ℂ] H} {c : Profile κ} {v : κ → ℝ}

def shiftSource (v : κ → ℝ) : Profile κ := staticSource (fun i => -(v i:ℂ))

theorem shiftSource_bound (hv : ‖v‖ ≤ R) : BoundedField (shiftSource v) R where
  nonneg := (norm_nonneg _).trans hv
  meas _ := measurable_const
  bound _ i := by simpa [shiftSource,staticSource] using (norm_le_pi_norm v i).trans hv

omit [FiniteDimensional ℂ H] in
theorem sourceMap_shift (X : κ → H →ₗ[ℂ] H) (v : κ → ℝ) (s : ℝ) :
    sourceMap X (shiftSource v) s = -field X v := by
  simp [sourceMap,shiftSource,staticSource,field,Finset.sum_neg_distrib]

omit [FiniteDimensional ℂ H] in
theorem field_rescale (X : κ → H →ₗ[ℂ] H) (v : κ → ℝ) (s : ℝ) :
    field X (s • v) = rescale (field X v) s := by
  simp only [field,rescale,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,ofReal_mul,smul_smul]

theorem ratio_of_constant (hρ : ρ.Faithful) (hT : T.IsSymmetric)
    (hc : BoundedField c R) (hp : ∀ s ∈ Ioo (0:ℝ) 1, sourceMap X c s = -T) :
    (gibbsRatio ρ hT:ℂ) = partition (records ρ X) c := by
  have he := (Program.start (ρ := ρ) (P := sourceMap X c)).step zero_le_one hT hp
  simpa only [sub_zero,ofReal_one,mul_one,heatedEvolution_trace] using (he.partition hρ hc).symm

theorem ratio_static (hρ : ρ.Faithful) (hX : ∀ i, (X i).IsSymmetric) (v : κ → ℝ) :
    (gibbsRatio ρ (field_symmetric hX v):ℂ) =
      partition (records ρ X) (shiftSource v) :=
  ratio_of_constant hρ _ (shiftSource_bound le_rfl) fun s _ => sourceMap_shift X v s

variable {W : ι → Marks κ} {i : ι}

theorem series_of_field (hρ : ρ.Faithful) (hX : ∀ j, (X j).IsSymmetric)
    (hw : W i = records ρ X) (hv : ‖v‖ ≤ R) :
    FieldSeries W i ρ (field X v) R := by
  intro s
  have hc := shiftSource_bound (v := (-s) • v) (R := |s| * R)
    (by rw [norm_smul,Real.norm_eq_abs,abs_neg]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg _))
  refine ⟨_,_,_,gibbs_rescale ρ (field_symmetric hX v) s,hc,?_⟩
  rw [hw]
  exact ratio_of_constant hρ _ hc fun t _ => by rw [sourceMap_shift,field_rescale]

theorem series_of_label (hρ : ρ.Faithful) (hX : ∀ j, (X j).IsSymmetric)
    (hw : W i = records ρ X) (j : κ) : FieldSeries W i ρ (X j) 1 := by
  classical
  have hv : ‖(Pi.single j (1:ℝ) : κ → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    rw [Pi.single_apply]
    split <;> simp
  have he : field X (Pi.single j (1:ℝ)) = X j := by
    simp [field,Pi.single_apply,ite_smul]
  rw [← he]
  exact series_of_field hρ hX hw hv

omit [FiniteDimensional ℂ H] [Fintype κ] in
theorem ThermalFields.symmetric (h : ThermalFields ρ X C b) (j : κ) :
    (X j).IsSymmetric := (h.cap j).symmetry

theorem ThermalFields.sources (h : ThermalFields ρ X C b) :
    SourceBound ρ X (fun _ => fieldScale κ (C*4^b) b 1) b :=
  (angleBound_of_thermal (ι := Unit) (ρ := fun _ => ρ) (X := fun _ => X)
    (fun _ => h)).sources (i := ()) h.faithful (fun _ => zero_le_one)
    (series_of_label h.faithful h.symmetric rfl)

theorem ThermalFields.pressure (h : ThermalFields ρ X C b) (hv : ‖v‖ ≤ R) :
    Real.log (gibbsRatio ρ (field_symmetric h.symmetric v)) ≤
      2 + (2 * (C*4^b * normalizer b * Fintype.card κ * R)) ^ ((1-b)⁻¹) :=
  (angleBound_of_thermal (ι := Unit) (ρ := fun _ => ρ) (X := fun _ => X)
    (fun _ => h)).pressure (shiftSource_bound hv) () (gibbsRatio_pos _ _)
    (ratio_static h.faithful h.symmetric v)

end Quench.Protocol
end
