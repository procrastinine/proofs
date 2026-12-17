import Kpz.ThermalPressure.JointPacketMass

/-!
# Static spectral mass on any set over a momentum interval
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

open scoped InnerProductSpace
open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

variable [MeasurableSpace X] [BorelSpace X]

open Kpz.Setting
variable {A : Model E R ρ} {D : Transform ρ e}
  {δ σ C B k : ℝ} {s : Set X} {N : ℕ}

/-- A spectral event supported within chordal distance `δ` of momentum
`k`. The number `σ` bounds the lattice gradient on it and at its centre. -/
structure Arc (A : Model E R ρ) (s : Set X) (k δ σ : ℝ) : Prop where
  measurable : MeasurableSet s
  pos : 0 < δ
  small : δ ≤ 1
  center : ‖1-ph k 1‖ ≤ σ
  cover : ∀ y ∈ s, ‖1-ph k 1*A.space 1 y‖ ≤ δ
  radius : ∀ y ∈ s, ‖A.delta y‖ ≤ σ

def waveMass (E : Equilibrium H) (v : H) := ∑' m : ℤ, ‖⟪v,E.T m v⟫_ℂ‖

lemma waveMass_nonneg (E : Equilibrium H) (v : H) : 0 ≤ waveMass E v :=
  tsum_nonneg fun _ => norm_nonneg _

namespace Arc

variable (I : Arc A s k δ σ)

include I in
lemma local_mass (D : Transform ρ e) {v : H} (hv : v ∈ E.core) :
    ∫ y in s, ‖coeff D v y‖^2 ∂cyclicLaw ρ e ≤ 8*δ*waveMass E v := by
  have hs := E.summable_corr hv hv 0
  simp_rw [E.time_zero] at hs
  exact (A.packet_mass D v I.pos I.measurable I.cover).trans
    (mul_le_mul_of_nonneg_left (E.packet_sq_le _ _ _ hs)
      (mul_nonneg (by norm_num) I.pos.le))

include I in
lemma mass (he : ‖e‖ = 1) (hc : e ∈ E.core) :
    (cyclicLaw ρ e).real s ≤ 8*δ*waveMass E e := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability _ _ he
  obtain ⟨D⟩ := transform_exists ρ he
  apply le_trans _ (I.local_mass D hc)
  have hh : ∀ᵐ y ∂cyclicLaw ρ e, coeff D e y = 1 := by
    rw [coeff_mem D (cyclicSpace_generator _ _)]
    exact D.normalized
  have ht : (fun y => ‖coeff D e y‖^2) =ᵐ[(cyclicLaw ρ e).restrict s] fun _ => (1:ℝ) := by
    filter_upwards [ae_restrict_of_ae hh] with y hy
    simp [hy]
  rw [integral_congr_ae ht,setIntegral_const,smul_eq_mul,mul_one]

end Arc

end Joint

end Kpz.ThermalPressure
