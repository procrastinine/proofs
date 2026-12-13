module

public import Squeezing.WardTransfer
public import Squeezing.FieldGroundGraph

@[expose] public section

/-!
# Squeezing from reflection estimates on bond fields

A permutation labels N oriented bonds, one leaving and one entering
each site. Assigning one half to every bond realizes the total charge.
Spin reversal centers every bond field in an isolated ground state, so
the transfer criterion for these sources bounds the squeezing directly.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity HybridGibbs ChainOperators Parity Exchange
open scoped InnerProductSpace Topology

variable {N : ℕ} {H Q : Op N} {ψ : Space N} {E Δ : ℝ}

/-- A symmetry maps an isolated normalized ground state to itself
up to phase, so observables that reverse sign have zero mean. -/
theorem odd_centered (g : Ground H E ψ) (hΔ : 0 < Δ) (gap : Gap H E ψ Δ)
    (U : Space N ≃ₗᵢ[ℂ] Space N) (hc : ∀ v, U (H v) = H (U v))
    (ho : ∀ v, U (Q v) = -Q (U v)) : inner ℂ ψ (Q ψ) = 0 := by
  obtain ⟨α, w, hv, hw, hn, he⟩ := g.split (U ψ)
  have hz : expval (above H E) (U ψ) = 0 := by
    have heig : H (U ψ) = (E : ℂ) • U ψ := by rw [← hc, g.eigen, map_smul]
    rw [above_form, expval, heig, inner_smul_right, Complex.re_ofReal_mul, norm_square, sub_self]
  have hzero : w = 0 := by
    have h := gap w hw
    rw [← he, hz] at h
    by_contra hne
    exact not_lt.mpr h (mul_pos hΔ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)))
  rw [hzero, add_zero] at hv
  rw [hzero, norm_zero, U.norm_map, g.unit] at hn
  have ha : ‖α‖^2 = 1 := by linarith
  have hu := U.inner_map_map ψ (Q ψ)
  rw [ho, hv, map_smul, inner_neg_right, inner_smul_left, inner_smul_right, ← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha, Complex.ofReal_one,
    one_mul] at hu
  exact neg_eq_self.mp hu

abbrev BondCoefficients (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Sum of the two axial spins at the ends of each weighted bond. -/
def bondSource (p : Equiv.Perm (Fin N)) (a : BondCoefficients N) : Op N :=
  diagonal (fun x => ∑ i, (a i : ℂ) * (z x i + z x (p i)))

def uniformBond (N : ℕ) : BondCoefficients N := WithLp.toLp 2 (fun _ => 1/2)

theorem bondSource_uniform (p : Equiv.Perm (Fin N)) :
    bondSource p (uniformBond N) = jz N := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  change (∑ i, (((1/2 : ℝ)) : ℂ) * (z x i + z x (p i))) * v x =
    (∑ i, z x i) * v x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp p (z x)]
  push_cast
  ring

theorem uniformBond_norm (N : ℕ) : ‖uniformBond N‖^2 = (N:ℝ)/4 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [uniformBond]
  ring

theorem bondSource_norm (p : Equiv.Perm (Fin N)) (a : BondCoefficients N) :
    ‖bondSource p a‖ ≤ Real.sqrt N * ‖a‖ := by
  apply diagonal_norm _ _ (by positivity)
  intro x
  have hz (i : Fin N) : ‖z x i‖ = (1:ℝ)/2 := by unfold z; split <;> norm_num
  calc
    _ ≤ ∑ i, ‖(a i : ℂ) * (z x i + z x (p i))‖ := norm_sum_le ..
    _ ≤ ∑ i, ‖a i‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real]
      have h : ‖z x i + z x (p i)‖ ≤ 1 := by
        refine (norm_add_le _ _).trans ?_
        rw [hz, hz]; norm_num
      exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (mul_one _).le
    _ ≤ _ := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
      simpa using! Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin N => (1:ℝ)) (fun i => ‖a i‖)

theorem bond_sources (p : Equiv.Perm (Fin N)) (g : Ground H E ψ)
    (hΔ : 0 < Δ) (gap : Gap H E ψ Δ) (hc : ∀ v, allX N (H v) = H (allX N v)) :
    Sources (bondSource p) ψ (Real.sqrt N) := by
  refine ⟨?_, ?_, ?_, bondSource_norm p, Real.sqrt_nonneg _⟩
  · intro a v w
    apply diagonal_symmetric
    intro x
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz (j : Fin N) : star (z x j) = z x j := by unfold z; split <;> norm_num
    rw [star_mul, star_add, hz, hz, mul_comm, Complex.star_def, Complex.conj_ofReal]
  · intro a
    apply odd_centered g hΔ gap (allX N) hc
    intro v
    apply PiLp.ext
    intro x
    simp only [bondSource, allX_apply, diagonal_apply, z_complement, ←neg_add, mul_neg,
      Finset.sum_neg_distrib, neg_mul, PiLp.neg_apply]
  · intro t a
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro x
    simp [bondSource, mul_assoc, ← Finset.mul_sum]

/-- Susceptibility per site obtained from the transfer approximation.
Only the errors D and ε are multiplied by the number M of cuts. -/
def transferCost (N M : ℕ) (δ τ D C ε Δ : ℝ) : ℝ :=
  (C/τ + M*((ε + 4*D*Real.sqrt N/Δ)/τ)) / loss δ / 2

theorem reflection_squeezing {I : Type*} [Fintype I] [Nonempty I]
    {E₀ h a b K δ τ D C ε : ℝ} {v : Space N}
    (p : Equiv.Perm (Fin N)) (c : Cuts I (BondCoefficients N) δ)
    (hc : Commute H (jz N)) (hp : ∀ w, allX N (H w) = H (allX N w))
    (g₀ : Ground H E₀ v) (g : Ground (field H (jx N) h) E ψ)
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hscale : 1 ≤ h*(N : ℝ)^2)
    (hsmall : b*K ≤ 2*a)
    (horder : a*(N : ℝ)^2 ≤ ‖jx N v‖^2)
    (hcost : expval (comm (jx N) (comm H (jx N))) v ≤ K*N)
    (hΔ : 0 < Δ) (gap : Gap (field H (jx N) h) E ψ Δ)
    (hd : 0 < loss δ) (hτ : 0 < τ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (ht : TransferFamily c (field H (jx N) h) (bondSource p) E τ D C ε) :
    let m := fraction a b
    let χ := transferCost N (Fintype.card I) δ τ D C ε Δ
    m*N ≤ expval (jx N) ψ ∧
    expval (jz N) ψ = 0 ∧ 4*‖jz N ψ‖^4 ≤ χ*N*h*expval (jx N) ψ ∧
    Conjecture.squeezeWitness ψ (Real.sqrt (χ*h/(4*m^3))) := by
  have hs : ∀ w, allX N (field H (jx N) h w) = field H (jx N) h (allX N w) := by
    intro w
    simp only [field, sub_apply, smul_apply, map_sub, map_smul, hp, allX_jx]
  have hz := bond_sources p g hΔ gap hs
  have hh := ht.susceptibility c hz g hΔ gap hd hτ hD hC hε (uniformBond N)
  rw [bondSource_uniform, uniformBond_norm] at hh
  apply ordered_squeezing hc g₀ g hN ha hb hscale hsmall horder hcost
  convert! hh using 1
  unfold transferCost
  ring

end Squeezing.FieldGround
