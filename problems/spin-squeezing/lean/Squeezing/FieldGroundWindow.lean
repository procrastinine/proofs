module

public import Squeezing.FieldGroundCharge
public import Squeezing.FieldGroundTilt

@[expose] public section

/-!
# Low-energy spin order gives a Heisenberg-squeezed state

The input has definite charge and bounded excess mean energy on the
inverse-volume scale. It need not be an energy eigenstate. A single linear
filter prepares a state whose charge stays bounded, whose mean spin is
macroscopic, and whose excess energy is on the same scale.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators FieldRotation
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {E C R K a q : ℝ} {g : Space N}

/-- Bounds on the mean energy measured from E and on the rms axial charge. -/
structure Window (H : Op N) (E C R : ℝ) (ψ : Space N) : Prop where
  unit : ‖ψ‖ = 1
  excess : (N : ℝ) * (expval H ψ - E) ≤ C
  charge : ‖jz N ψ‖ ≤ R

/-- A symmetry-preserving state with collective order. Its density matrix
is invariant under the full charge rotation. -/
def SectorOrder (H : Op N) (E C R a : ℝ) : Prop :=
  ∃ (g : Space N) (q : ℝ), Window H E C R g ∧ jz N g = (q : ℂ) • g ∧
    a * (N : ℝ)^2 ≤ ‖jx N g‖^2

/-- A state of macroscopic contrast with an ordinary Wineland witness. -/
def WindowSqueezing (H : Op N) (E C R m B : ℝ) : Prop :=
  ∃ ψ : Space N, Window H E C R ψ ∧ m*N ≤ expval (jx N) ψ ∧
    Conjecture.squeezeWitness ψ (B/N)

/-- Energy of the coherent superposition is exactly the average of the
energies of its normalized components. -/
theorem balanced_energy (hs : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N))
    (hg : jz N g = (q : ℂ) • g) (hp : 0 < ‖jx N g‖) (E : ℝ) :
    expval H (balanced g) - E =
      (expval H g - E + (expval H (jx N g) - E*‖jx N g‖^2)/‖jx N g‖^2) / 2 := by
  have hor : inner ℂ (jx N g) (H g) = 0 := by
    rw [← inner_conj_symm, charge_orthogonal hg hc, map_zero]
  change expval H (((1/Real.sqrt 2 : ℝ) : ℂ) • trial g (jx N g) (1/‖jx N g‖)) - E = _
  rw [scaled_form, sqrt_factor, trial_form hs, hor, Complex.zero_re]
  field_simp
  ring

def filteredExcess (C K a : ℝ) : ℝ := (C + (C/2+K)/a)/2

theorem balanced_window (hs : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N))
    (hE : ∀ v, E * ‖v‖^2 ≤ expval H v)
    (hlocal : ‖comm (jx N) (comm H (jx N))‖ ≤ K*N)
    (hN : 0 < (N : ℝ)) (ha : 0 < a)
    (hw : Window H E C R g) (hg : jz N g = (q : ℂ) • g)
    (horder : a * (N : ℝ)^2 ≤ ‖jx N g‖^2) :
    Window H E (filteredExcess C K a) (R+1) (balanced g) ∧
    Real.sqrt a * N ≤ expval (jx N) (balanced g) := by
  have hp : 0 < ‖jx N g‖ := by nlinarith [norm_nonneg (jx N g), mul_pos ha (sq_pos_of_pos hN)]
  obtain ⟨hu,hx⟩ := balanced_moments hg hw.unit hp
  refine ⟨⟨hu, ?_, ?_⟩, ?_⟩
  · have hxE := filter_energy_sq hs hE (x_symmetric N) (by positivity) (jx_norm N) g
    rw [hw.unit, one_pow, mul_one, mul_one] at hxE
    have hterm : expval H (jx N g) - E*‖jx N g‖^2 ≤ (C/2+K)*N := by
      linarith only [hxE, hlocal, mul_le_mul_of_nonneg_left hw.excess hN.le]
    have hC : 0 ≤ C := by
      have h := hE g
      rw [hw.unit, one_pow, mul_one] at h
      exact (mul_nonneg hN.le (sub_nonneg.mpr h)).trans hw.excess
    have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hlocal) hN
    have hc' : (N : ℝ) * ((expval H (jx N g) - E*‖jx N g‖^2)/‖jx N g‖^2) ≤
        (C/2+K)/a := by
      rw [←mul_div_assoc, div_le_div_iff₀ (by positivity) ha]
      linarith only [mul_le_mul_of_nonneg_left hterm (mul_pos ha hN).le,
        mul_le_mul_of_nonneg_left horder (show 0 ≤ C/2 + K by positivity)]
    rw [balanced_energy hs hc hg hp]
    unfold filteredExcess
    linarith only [hw.excess, hc']
  · have hq := hw.charge
    rw [hg, norm_smul, hw.unit, mul_one, Complex.norm_real, Real.norm_eq_abs] at hq
    exact (balanced_charge_norm hg hw.unit hp).trans (by linarith)
  · rw [hx]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    rwa [mul_pow, Real.sq_sqrt ha.le]

theorem SectorOrder.squeeze (hw : SectorOrder H E C R a)
    (hs : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N))
    (hE : ∀ v, E * ‖v‖^2 ≤ expval H v)
    (hlocal : ‖comm (jx N) (comm H (jx N))‖ ≤ K*N)
    (hN : 0 < (N : ℝ)) (ha : 0 < a) :
    WindowSqueezing H E (filteredExcess C K a) (R+1) (Real.sqrt a)
      (tiltCost (Real.sqrt a) (R+1)) := by
  obtain ⟨g,q,hg,hq,hord⟩ := hw
  obtain ⟨hw,hx⟩ := balanced_window hs hc hE hlocal hN ha hg hq hord
  exact ⟨balanced g, hw, hx, tilted_witness hN (Real.sqrt_pos.mpr ha) hw.unit hx hw.charge⟩

end Squeezing.FieldGround
