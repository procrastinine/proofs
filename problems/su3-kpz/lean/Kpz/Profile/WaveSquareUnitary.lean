module

public import Kpz.Profile.WaveSquareCoordinate
public import Kpz.Profile.WaveSquareMoments

/-!
# Distribution of the squared mass on a coordinate subspace

Summing the rotation identities over pairs on opposite sides of the
coordinate cut gives the beta moment recursion. No independent
Gaussian representation of a random orthonormal basis is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Square

open Rotation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : ℕ} {X : Ω → Fin D → ℂ}

private lemma pair_sum {x : Fin D → ℂ} (h : ∑ i, ‖x i‖^2 = 1)
    (s : Finset (Fin D)) (p : ℕ) :
    (∑ i ∈ s, ∑ j ∈ sᶜ, Rotation.pair s p i j x) =
    ((s.card:ℝ)+p)*mass s x^p - ((D:ℝ)+p)*mass s x^(p+1) := by
  have hC : ∑ j ∈ sᶜ, ‖x j‖^2 = 1-mass s x := by
    unfold mass
    rw [eq_sub_iff_add_eq',Finset.sum_add_sum_compl,h]
  have hM : ∑ i ∈ s, ‖x i‖^2 = mass s x := rfl
  have hA : (∑ i ∈ s, ∑ j ∈ sᶜ, ‖x i‖^2 * ‖x j‖^2) =
      mass s x * (1-mass s x) := by
    simp_rw [← Finset.mul_sum,hC,← Finset.sum_mul,hM]
  have hB : (∑ i ∈ s, ∑ j ∈ sᶜ, (‖x j‖^2 - ‖x i‖^2)) =
      s.card*(1-mass s x) - ((D:ℝ)-s.card)*mass s x := by
    have hs : s.card ≤ D := by simpa using s.card_le_univ
    simp_rw [Finset.sum_sub_distrib,hC,Finset.sum_const,nsmul_eq_mul,
      ← Finset.mul_sum,hM,Finset.card_compl,Fintype.card_fin,Nat.cast_sub hs]
  let L := (p:ℝ)*mass s x^(p-1)
  let M := mass s x^p
  have hsum : (∑ i ∈ s, ∑ j ∈ sᶜ, Rotation.pair s p i j x) =
      L * (∑ i ∈ s, ∑ j ∈ sᶜ, ‖x i‖^2 * ‖x j‖^2) +
      M * (∑ i ∈ s, ∑ j ∈ sᶜ, (‖x j‖^2 - ‖x i‖^2)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,Rotation.pair,L,M]
  have hp : L * mass s x = p*M := by
    unfold L M
    cases p with
    | zero => simp
    | succ p => rw [Nat.succ_sub_one,pow_succ,mul_assoc]
  rw [hsum,hA,hB,← mul_assoc,hp,pow_succ]
  unfold M
  ring

lemma UnitaryLaw.moment (h : UnitaryLaw μ X) (s : Finset (Fin D)) (p : ℕ) :
    ((D:ℝ)+p) * (∫ ω, mass s (X ω) ^ (p+1) ∂μ) =
      ((s.card:ℝ)+p) * ∫ ω, mass s (X ω) ^ p ∂μ := by
  have hu (i : Fin D) (hi : i ∈ s) :
      Integrable (fun ω => ∑ j ∈ sᶜ, Rotation.pair s p i j (X ω)) μ ∧
      (∫ ω, ∑ j ∈ sᶜ, Rotation.pair s p i j (X ω) ∂μ) = 0 := by
    have ht j (hj : j ∈ sᶜ) := h.pair hi (Finset.mem_compl.mp hj) p
    refine ⟨integrable_finsetSum _ fun j hj => (ht j hj).1,?_⟩
    rw [integral_finsetSum _ fun j hj => (ht j hj).1]
    exact Finset.sum_eq_zero fun j hj => (ht j hj).2
  have hz : (∫ ω, ∑ i ∈ s, ∑ j ∈ sᶜ, Rotation.pair s p i j (X ω) ∂μ) = 0 := by
    rw [integral_finsetSum _ fun i hi => (hu i hi).1]
    exact Finset.sum_eq_zero fun i hi => (hu i hi).2
  have hi (n : ℕ) : Integrable (fun ω => mass s (X ω)^n) μ := by
    have hm := h.measurable
    refine (integrable_const (1:ℝ)).mono'
      (((measurable_mass s).comp hm).aestronglyMeasurable.pow n) ?_
    filter_upwards [h.unit] with ω hω
    have hs := mass_le hω s
    rw [Real.norm_of_nonneg (pow_nonneg hs.1 _)]
    exact pow_le_one₀ hs.1 hs.2
  rw [integral_congr_ae (h.unit.mono fun _ hω => pair_sum hω s p),
    integral_sub ((hi p).const_mul _) ((hi (p+1)).const_mul _),
    integral_const_mul,integral_const_mul,sub_eq_zero] at hz
  exact hz.symm

theorem BetaLaw.of_unitary (h : UnitaryLaw μ X) (s : Finset (Fin D)) (ha : 0 < s.card) :
    BetaLaw μ (fun ω => ∑ i ∈ s, ‖X ω i‖^2) s.card D := by
  have hm := h.measurable
  refine of_recurrence ha (by simpa using s.card_le_univ)
    ((measurable_mass s).comp hm) (h.unit.mono fun _ hω => mass_le hω s)
    (fun hs => ?_) (h.moment s)
  have hs' := s.card_eq_iff_eq_univ.mp (by simpa using hs)
  simpa [mass,hs'] using h.unit

end Kpz.Profile.UniformColour.Certificate.Square
