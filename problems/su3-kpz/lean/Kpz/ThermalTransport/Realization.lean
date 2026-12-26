import Kpz.ThermalTransport.MomentumFlow
import Kpz.ThermalTransport.Density

/-!
# Realization of thermal transport on a momentum Hilbert space

The physical spin and current have the same Hamiltonian in each momentum
space. Dividing both vectors by the square root of susceptibility gives
exactly the normalization in the spectral transport laws. Translation
acts by a scalar phase on the whole space, including null-vector quotients.
-/

noncomputable section

open Kpz.Setting Kpz.Yangian MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

namespace InvariantForm

variable (F : InvariantForm η)

/-- A spectral resolution of the thermal Hamiltonian. -/
def P : Set ℝ → F.H →L[ℂ] F.H := (Inputs.spectral F.U F.group).choose

theorem spectral : Inputs.SpecRes F.U F.P := (Inputs.spectral F.U F.group).choose_spec

end InvariantForm

namespace GibbsLimit

variable {f : Yangian.One d} (G : GibbsLimit η β f)

/-- The shift eigenvalue for the convention $e^{-ikx}$ in the Fourier series. -/
theorem momentum_translate (k : ℝ) (m : ℤ) (v : Loc d) :
    (G.momentum k).embed (translate m v) = conj (ph k m) • (G.momentum k).embed v := by
  let F := G.momentum k
  refine ext_inner_left ℂ fun z => ?_
  refine DenseRange.induction_on F.dense z
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro w
  change ⟪(G.momentum k).embed w,(G.momentum k).embed (translate m v)⟫_ℂ = _
  rw [inner_smul_right,G.momentum_inner,G.momentum_inner,← G.form.T_embed]
  exact G.equilibrium.phi_T_right _ _ _ _ _

theorem momentum_phase (k : ℝ) (m : ℤ) (z : (G.momentum k).H) :
    (G.momentum k).T m z = conj (ph k m) • z := by
  refine DenseRange.induction_on (G.momentum k).dense z
    (isClosed_eq ((G.momentum k).T m).continuous
      (continuous_id.const_smul (conj (ph k m)))) ?_
  intro v
  rw [InvariantForm.T_embed,G.momentum_translate]

/-- A wave normalized by the static susceptibility of the spin. -/
def normalized (q : One d) (k : ℝ) : Loc d →ₗ[ℂ] (G.momentum k).H :=
  (((Real.sqrt (G.susceptibility q))⁻¹ : ℝ) : ℂ) • (G.momentum k).embed

theorem normalized_pairing (q : One d) (hp : 0 < G.susceptibility q)
    (k t : ℝ) (v w : Loc d) :
    ⟪G.normalized q k v,(G.momentum k).U t (G.normalized q k w)⟫_ℂ =
      G.equilibrium.phi (G.form.embed v) (G.form.embed w) k t / G.susceptibility q := by
  rw [normalized,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,inner_smul_left,
    inner_smul_right,G.momentum_evolution,Complex.conj_ofReal,← mul_assoc,← sq,
    ← Complex.ofReal_pow, inv_pow,Real.sq_sqrt hp.le,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

theorem normalized_deriv (q : One d) (k t : ℝ) (v : Loc d) :
    HasDerivAt (fun u => (G.momentum k).U u (G.normalized q k v))
      ((G.momentum k).U t (G.normalized q k (Complex.I • η.Kloc v))) t := by
  unfold normalized
  simp only [LinearMap.smul_apply,map_smul]
  rw [smul_comm Complex.I]
  have hd := ((G.momentum k).deriv v t).const_smul
    (((Real.sqrt (G.susceptibility q))⁻¹ : ℝ) : ℂ)
  simp only [map_smul] at hd
  exact hd

/-- The normalized current is a physical observable of the completed
momentum space, with precisely the unsymmetrized current spectrum. -/
theorem current_measure (q : One d) (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (k : ℝ) :
    (G.momentum k).spectral.sm (G.normalized q k (spinCurrent η q)) =
      (G.charge q hc hp).spectrum.I k := by
  apply Measure.ext_of_charFun
  funext t
  rw [Inputs.SpecRes.charFun_sm,G.normalized_pairing q hp,Charge.spectral_current,
    G.charge_susceptibility]
  rfl

theorem spin_measure (q : One d) (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (k : ℝ) :
    (G.momentum k).spectral.sm (G.normalized q k (spinDensity q)) =
      (G.charge q hc hp).spectrum.S k := by
  apply Measure.ext_of_charFun
  funext t
  rw [Inputs.SpecRes.charFun_sm,G.normalized_pairing q hp,Charge.spectral_spin,
    G.charge_susceptibility]
  rfl

/-- The realization used in the row estimates, at any given momentum. -/
def realization (q : One d) (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (k : ℝ) : ThermalCurrent.Realization ((G.charge q hc hp).spectrum.I k) where
  H := (G.momentum k).H
  V := (G.momentum k).U
  P := (G.momentum k).P
  x := G.normalized q k (spinCurrent η q)
  group := (G.momentum k).group
  spectral := (G.momentum k).spectral
  measure := G.current_measure q hc hp k

theorem current_bound (q : One d) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) :
    ∃ M : ℝ, 0 < M ∧ ∀ k, ‖G.normalized q k (spinCurrent η q)‖^2 ≤ M := by
  obtain ⟨M,hM,h⟩ := (G.charge q hc hp).spectrum.currentBound
  refine ⟨M,hM,fun k => ?_⟩
  rw [← (G.momentum k).spectral.sm_real_univ,G.current_measure q hc hp k]
  exact h k

end GibbsLimit
end Kpz.ThermalTransport
