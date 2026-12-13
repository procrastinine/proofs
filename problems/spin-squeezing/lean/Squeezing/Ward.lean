module

public import Squeezing.TowerEnergy
public import Mathlib.Tactic
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-!
# Susceptibility and charge noise of a quantum ground state

A lower supporting parabola for the ground energy under an axial field
bounds the charge noise. Testing the energy at opposite fields cancels the
odd powers of the field. This proof does not need a simple eigenvalue or a
spectral gap. The double commutator with the conserved charge evaluates the
remaining energy cost exactly.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity Filter
open scoped InnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A normalized lowest-energy eigenvector. The variational inequality is
homogeneous, so trial vectors need no normalization. -/
structure Ground (H : V →L[ℂ] V) (E : ℝ) (ψ : V) : Prop where
  symmetric : H.toLinearMap.IsSymmetric
  unit : ‖ψ‖ = 1
  eigen : H ψ = (E : ℂ) • ψ
  minimum : ∀ v : V, E * ‖v‖^2 ≤ expval H v

/-- Apply a real field of strength h along the observable X. -/
def field (H X : V →L[ℂ] V) (h : ℝ) : V →L[ℂ] V := H - (h : ℂ) • X

theorem field_form (H X : V →L[ℂ] V) (h : ℝ) (v : V) :
    expval (field H X h) v = expval H v - h * expval X v := by
  change (inner ℂ v (H v - (h : ℂ) • X v)).re = _
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul]
  rfl

/-- An upper bound χ on the total zero-temperature axial susceptibility.
When the axial ground energy is twice differentiable and has zero slope,
this expresses that its second derivative is at least -χ. -/
def SusceptibilityBound (H Q : V →L[ℂ] V) (E χ : ℝ) : Prop :=
  ∀ c : ℝ, χ < c → ∀ᶠ u : ℝ in 𝓝 0,
    ∀ v : V, (E - c / 2 * u^2) * ‖v‖^2 ≤ expval (field H Q u) v

theorem norm_square (ψ : V) : (inner ℂ ψ ψ).re = ‖ψ‖^2 :=
  (@norm_sq_eq_re_inner ℂ V _ _ _ ψ).symm

theorem expval_square {Q : V →L[ℂ] V} (hq : Q.toLinearMap.IsSymmetric) (ψ : V) :
    expval (Q.comp Q) ψ = ‖Q ψ‖^2 := by
  have h : inner ℂ (Q ψ) (Q ψ) = inner ℂ ψ (Q (Q ψ)) := hq ψ (Q ψ)
  change (inner ℂ ψ (Q (Q ψ))).re = _
  rw [← h, norm_square]

theorem Ground.mean {H : V →L[ℂ] V} {ψ : V} {E : ℝ} (g : Ground H E ψ) :
    expval H ψ = E := by
  rw [expval, g.eigen, inner_smul_right, Complex.re_ofReal_mul, norm_square, g.unit]
  ring

def trial (ψ z : V) (u : ℝ) : V := ψ + (u : ℂ) • z

theorem trial_norm (ψ z : V) (u : ℝ) :
    ‖trial ψ z u‖^2 = ‖ψ‖^2 + 2 * u * (inner ℂ ψ z).re + u^2 * ‖z‖^2 := by
  have hs : ‖trial ψ z u‖^2 =
      ‖ψ‖^2 + 2 * (inner ℂ ψ ((u : ℂ) • z)).re + ‖(u : ℂ) • z‖^2 :=
    norm_add_sq (𝕜 := ℂ) _ _
  rw [hs, inner_smul_right, Complex.re_ofReal_mul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem trial_form {H : V →L[ℂ] V} (hH : H.toLinearMap.IsSymmetric) (ψ z : V) (u : ℝ) :
    expval H (trial ψ z u) = expval H ψ + 2 * u * (inner ℂ z (H ψ)).re +
      u^2 * expval H z := by
  have h : inner ℂ (H ψ) z = inner ℂ ψ (H z) := hH ψ z
  have hr : (inner ℂ (H ψ) z).re = (inner ℂ z (H ψ)).re := inner_re_symm (𝕜 := ℂ) (H ψ) z
  simp only [expval, trial, map_add, map_smul, inner_add_right, inner_add_left,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal, Complex.add_re,
    Complex.re_ofReal_mul, ← h, hr]
  ring

/-- Opposite fields on the two trial vectors remove every term odd in u. -/
theorem paired_trials {H Q : V →L[ℂ] V} {ψ : V} {E E' : ℝ}
    (g : Ground H E ψ) (hq : Q.toLinearMap.IsSymmetric) (z : V) (u h : ℝ)
    (hp : E' * ‖trial ψ z u‖^2 ≤ expval (field H Q h) (trial ψ z u))
    (hm : E' * ‖trial ψ z (-u)‖^2 ≤ expval (field H Q (-h)) (trial ψ z (-u))) :
    2 * h * u * (inner ℂ z (Q ψ)).re ≤
      (E-E') * (1 + u^2 * ‖z‖^2) + u^2 * (expval H z - E * ‖z‖^2) := by
  simp only [trial_norm, g.unit, field_form, trial_form g.symmetric, trial_form hq,
    g.mean] at hp hm
  linear_combination hp / 2 + hm / 2

/-- Variational duality with the charge source, for an arbitrary test
vector z in the ambient Hilbert space. -/
theorem SusceptibilityBound.test {H Q : V →L[ℂ] V} {E χ : ℝ} {ψ : V}
    (hb : SusceptibilityBound H Q E χ) (g : Ground H E ψ)
    (hq : Q.toLinearMap.IsSymmetric) (z : V) :
    2 * (inner ℂ z (Q ψ)).re ≤ χ / 2 + (expval H z - E * ‖z‖^2) := by
  let b := expval H z - E * ‖z‖^2
  let a := 2 * (inner ℂ z (Q ψ)).re
  suffices hh : 2 * (a - b) ≤ χ by
    change a ≤ χ / 2 + b
    linarith
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have flip : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_neg.tendsto (0 : ℝ))
  have lim : Tendsto (fun u : ℝ => c * (1 + u^2 * ‖z‖^2)) (𝓝[≠] 0) (𝓝 c) := by
    have hf : Continuous (fun u : ℝ => c * (1 + u^2 * ‖z‖^2)) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using! hf.tendsto 0)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    ((hb c hc).and (flip.eventually (hb c hc)))] with u hu h
  have hp := paired_trials g hq z u u (h.1 _)
    (by simpa only [neg_sq] using! h.2 (trial ψ z (-u)))
  have hn : u ≠ 0 := hu
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero hn)).mp
  dsimp only [a, b]
  linear_combination 2 * hp

/-- A bound on static susceptibility controls every matrix element of
the charge out of the ground state, even into a degenerate eigenspace. -/
theorem SusceptibilityBound.overlap {H Q : V →L[ℂ] V} {E χ : ℝ} {ψ : V}
    (hb : SusceptibilityBound H Q E χ) (g : Ground H E ψ)
    (hq : Q.toLinearMap.IsSymmetric) (z : V) :
    (inner ℂ z (Q ψ)).re^2 ≤ χ / 2 * (expval H z - E * ‖z‖^2) := by
  have hd : discrim (expval H z - E * ‖z‖^2) (-2 * (inner ℂ z (Q ψ)).re) (χ/2) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have h := hb.test g hq ((t : ℂ) • z)
    simp only [expval, map_smul, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, Complex.re_ofReal_mul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs] at h
    unfold expval
    linarith
  unfold discrim at hd
  linarith

theorem SusceptibilityBound.zero_mean {H Q : V →L[ℂ] V} {E χ : ℝ} {ψ : V}
    (hb : SusceptibilityBound H Q E χ) (g : Ground H E ψ)
    (hq : Q.toLinearMap.IsSymmetric) : expval Q ψ = 0 := by
  have hm := hb.overlap g hq ψ
  rw [g.mean, g.unit] at hm
  unfold expval
  nlinarith

/-- Susceptibility times the double-commutator sum rule bounds the
square of the charge variance. -/
theorem SusceptibilityBound.noise {H Q : V →L[ℂ] V} {E χ : ℝ} {ψ : V}
    (hb : SusceptibilityBound H Q E χ) (g : Ground H E ψ)
    (hq : Q.toLinearMap.IsSymmetric) :
    4 * ‖Q ψ‖^4 ≤ χ * expval (comm Q (comm H Q)) ψ := by
  have h := hb.overlap g hq (Q ψ)
  rw [norm_square] at h
  rw [double_commutator H Q ψ E g.symmetric hq g.eigen]
  linarith

/-- The field supplies the entire energy-weighted charge moment when H
conserves Q and the order component X has unit angular frequency. -/
theorem charge_commutator {H Q X : V →L[ℂ] V} (h : ℝ)
    (hHQ : Commute H Q) (hQX : comm Q (comm Q X) = X) :
    comm Q (comm (field H X h) Q) = (h : ℂ) • X := by
  have h1 : comm (field H X h) Q = (h : ℂ) • comm Q X := by
    apply ContinuousLinearMap.ext
    intro v
    have hc : H (Q v) = Q (H v) := congrArg (fun A : V →L[ℂ] V => A v) hHQ.eq
    change H (Q v) - (h : ℂ) • X (Q v) - Q (H v - (h : ℂ) • X v) =
      (h : ℂ) • (Q (X v) - X (Q v))
    rw [map_sub, map_smul, hc, smul_sub]
    abel
  rw [h1]
  calc
    _ = (h : ℂ) • comm Q (comm Q X) := by
      apply ContinuousLinearMap.ext
      intro v
      change Q ((h : ℂ) • comm Q X v) - (h : ℂ) • comm Q X (Q v) =
        (h : ℂ) • (Q (comm Q X v) - comm Q X (Q v))
      rw [map_smul, smul_sub]
    _ = _ := by rw [hQX]

theorem field_noise {H Q X : V →L[ℂ] V} {E h χ : ℝ} {ψ : V}
    (hHQ : Commute H Q) (hQX : comm Q (comm Q X) = X)
    (hq : Q.toLinearMap.IsSymmetric)
    (g : Ground (field H X h) E ψ)
    (hb : SusceptibilityBound (field H X h) Q E χ) :
    expval Q ψ = 0 ∧ variance Q ψ = ‖Q ψ‖^2 ∧
      4 * ‖Q ψ‖^4 ≤ χ * h * expval X ψ := by
  have hm := hb.zero_mean g hq
  refine ⟨hm, ?_, ?_⟩
  · rw [variance, hm, expval_square hq]
    ring
  · have ht := hb.noise g hq
    rw [charge_commutator h hHQ hQX] at ht
    change 4 * ‖Q ψ‖^4 ≤ χ * (inner ℂ ψ ((h : ℂ) • X ψ)).re at ht
    rw [inner_smul_right, Complex.re_ofReal_mul, ← mul_assoc] at ht
    exact ht

end Squeezing.Ward
