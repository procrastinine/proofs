module

public import Mbl.Counting.PowerSeparation

/-!
# Extensive current against a remote change of energy

A nonzero trace overlap of the cut current with the extensive current
persists if the time evolution changes the latter only near the ends.
Because the cut current is traceless, approximating the end correction
does not require subtracting its trace.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Mbl.Memory.Ising Mbl.Memory.ProductSystem Mbl.Counting.Ballistic

section Pair

variable {K : Type*} [Fintype K] [DecidableEq K] {H J M : Matrix K K ℂ}
    {s δ d : ℝ}

omit [DecidableEq K] in
theorem flux_centered (H M : Matrix K K ℂ) : tau (flux H M) = 0 := by
  rw [flux,tau_smul,tau_sub,tau_cycle,sub_self,mul_zero]

omit [DecidableEq K] in
private theorem flux_adjoint_centered (H M : Matrix K K ℂ) : tau (star (flux H M)) = 0 := by
  rw [flux,star_smul,star_sub,star_mul,star_mul,tau_smul,tau_sub,tau_cycle,sub_self,mul_zero]

/-- Test the energy increment against a current which need only be
approximately conserved in its pairing with the local cut flux. -/
theorem integrated_error (hh : H.IsHermitian) (hs : 0 ≤ s)
    (h : ∀ t ∈ Set.Icc (-s) 0,
      |tracePair (flux H M) (orbit H J t-J)| ≤ δ) :
    |tracePair J (coords (star (propagator H s)) M-M) - s*tracePair J (flux H M)| ≤ s*δ := by
  have he : coords (star (propagator H s)) M = orbit H M s := by
    rw [coords,star_star,orbit,mixedOrbit]
  let f := fun t => tracePair J (orbit H (flux H M) t)
  have hf : Continuous f := by
    unfold f tracePair
    have ho := Mbl.LateTime.orbit_continuous hh (flux H M)
    fun_prop
  have hp : ∀ t ∈ Set.uIoc 0 s, ‖f t - tracePair J (flux H M)‖ ≤ δ := by
    rw [Set.uIoc_of_le hs]
    intro t ht
    unfold f
    rw [Real.norm_eq_abs,shift_pair hh,tracePair_comm J (flux H M),← Mbl.Sun.pair_sub]
    exact h (-t) ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1.le⟩
  have ha := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := s) (f := fun t => f t - tracePair J (flux H M)) hp
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg hs] at ha
  rw [he,← integrated_pair hh]
  exact ha.trans_eq (mul_comm _ _)

/-- Either sign of the initial overlap suffices. -/
theorem overlap (hh : H.IsHermitian) (hs : 0 ≤ s)
    (h : ∀ t ∈ Set.Icc (-s) 0,
      |tracePair (flux H M) (orbit H J t-J)| ≤ δ)
    (ho : d+δ ≤ |tracePair J (flux H M)|) :
    d*s ≤ |tracePair J (coords (star (propagator H s)) M-M)| := by
  have hi := integrated_error hh hs h
  have he := norm_sub_norm_le (s*tracePair J (flux H M))
    (tracePair J (coords (star (propagator H s)) M-M))
  simp only [Real.norm_eq_abs] at he
  rw [abs_sub_comm,abs_mul,abs_of_nonneg hs] at he
  linarith only [hi,he,mul_le_mul_of_nonneg_left ho hs]

end Pair

section Locality

variable {I : Type*} {σ : I → Type*} [DecidableEq I] [Fintype I]
    [∀ i, DecidableEq (σ i)] [∀ i, Fintype (σ i)] [Nonempty (Config σ)]
    {H J M : Op σ} {S T : Finset I} {s d ε : ℝ}

/-- No enlargement factor occurs in testing a distant approximant
against a strictly local cut current. -/
theorem distant_flux {A₀ : Op σ} (A : Op σ)
    (hF : OnSites S (flux H M)) (hA : OnSites T A₀) (hst : Disjoint S T) :
    |tracePair (flux H M) A| ≤ ‖flux H M‖ * ‖A-A₀‖ := by
  have he : tracePair (flux H M) A = (tau (star (flux H M)*A)).re := by
    rw [tracePair,tau,← Complex.ofReal_natCast,Complex.div_ofReal_re]
  have h₀ := factor hF.adjoint hA hst
  rw [flux_adjoint_centered,zero_mul] at h₀
  have h := norm_pair (star (flux H M)) (A-A₀)
  rw [mul_sub,tau_sub,h₀,sub_zero,norm_star] at h
  rw [he]
  exact (Complex.abs_re_le_norm _).trans h

/-- A local approximation to the change of the extensive current on
the two end regions implies the linear overlap estimate in the phase test.
The approximants may depend on time without any measurability assumption. -/
theorem overlap_of_ends (hh : H.IsHermitian) (hs : 0 ≤ s)
    (hF : OnSites S (flux H M)) (hst : Disjoint S T)
    (he : ∀ t ∈ Set.Icc (-s) 0, ∃ A₀ : Op σ, OnSites T A₀ ∧ ‖orbit H J t-J-A₀‖ ≤ ε)
    (ho : d+‖flux H M‖*ε ≤ |tracePair J (flux H M)|) :
    d*s ≤ |tracePair J (coords (star (propagator H s)) M-M)| := by
  refine overlap hh hs ?_ ho
  intro t ht
  obtain ⟨A₀,hA,hx⟩ := he t ht
  exact (distant_flux _ hF hA hst).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

end Locality

end Mbl.Counting.Power
