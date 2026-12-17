import Kpz.ThermalCorrected.SymmetricProbe
import Kpz.ThermalHierarchy.RingDynamics

/-!
# Measuring a finite wave in the symmetrized Gibbs norm

A matrix and its adjoint give two Hilbert–Schmidt vectors. Their real
inner product is the symmetrized thermal pairing. The Hamiltonian in
the Gibbs exponent may differ from the dynamical Hamiltonian if they
commute, which allows a conserved field.
-/

noncomputable section

open Matrix MeasureTheory Filter Set Kpz.ThermalCurrent Kpz.ThermalState Kpz.Singlet Kpz.Lax
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

open timeSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ} {β L : ℝ}

namespace Weighted

abbrev waveSpace (ι : Type) [Fintype ι] :=
  WithLp 2 (EuclideanSpace ℂ (ι × ι) × EuclideanSpace ℂ (ι × ι))

/-- The physical normalization can include the length of the wave
and the susceptibility. -/
def wave (K : Matrix ι ι ℂ) (β L : ℝ) : Matrix ι ι ℂ →ₗ[ℝ] waveSpace ι where
  toFun X := WithLp.toLp 2 (perSite K β (2*L) X,perSite K β (2*L) Xᴴ)
  map_add' X Y := by simp [perSite,smul_add]; rfl
  map_smul' c X := by
    simp only [RingHom.id_apply,← Complex.coe_smul,conjTranspose_smul,
      perSite,map_smul,smul_comm ((Real.sqrt _ : ℂ)⁻¹)]
    rfl

abbrev waveMotion (H : Matrix ι ι ℂ) := pairMotion (motion H) (motion H)

theorem wave_group (hH : Hᴴ = H) : Inputs.UGroup (waveMotion H) :=
  pair_group (motion_group H hH) (motion_group H hH)

theorem motion_other (hc : Commute H K) (β L : ℝ) (t : ℝ) (X : Matrix ι ι ℂ) :
    motion H t (perSite K β L X) = perSite K β L (evo H t X) := by
  rw [perSite,perSite,map_smul]
  change _ • motion H t (hsEquiv (X * weight K (β/2))) =
    _ • hsEquiv (evo H t X * weight K (β/2))
  rw [motion_hs,evo_mul,evo_of_commute (commute_weight K _ hc.symm).symm]

theorem wave_evo (hH : Hᴴ = H) (hc : Commute H K) (β L : ℝ) (t : ℝ)
    (X : Matrix ι ι ℂ) :
    waveMotion H t (wave K β L X) = wave K β L (evo H t X) := by
  rw [waveMotion,pair_apply]
  change WithLp.toLp 2 (motion H t (perSite K β (2*L) X),
    motion H t (perSite K β (2*L) Xᴴ)) = WithLp.toLp 2
      (perSite K β (2*L) (evo H t X),perSite K β (2*L) (evo H t X)ᴴ)
  rw [motion_other hc,motion_other hc,evo_conjTranspose hH]

open scoped Matrix.Norms.Frobenius in
theorem wave_derivative (hH : Hᴴ = H) (hc : Commute H K) (β L : ℝ)
    (X : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun u => waveMotion H u (wave K β L X))
      (waveMotion H t (wave K β L (spinDeriv H X))) t := by
  simp_rw [wave_evo hH hc]
  exact (wave K β L).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_evo H X t)

variable [Nonempty ι]

def symPair (K : Matrix ι ι ℂ) (β : ℝ) (X Y : Matrix ι ι ℂ) :=
  (gibbs K β (Xᴴ*Y) + gibbs K β (Y*Xᴴ))/2

theorem wave_inner (hK : Kᴴ = K) (β : ℝ) (hL : 0 < L) (X Y : Matrix ι ι ℂ) :
    (⟪wave K β L X,wave K β L Y⟫_ℂ).re = (symPair K β X Y).re / L := by
  have h : 0 < 2*L := by positivity
  rw [WithLp.prod_inner_apply]
  change (⟪perSite K β (2*L) X,perSite K β (2*L) Y⟫_ℂ +
    ⟪perSite K β (2*L) Xᴴ,perSite K β (2*L) Yᴴ⟫_ℂ).re = _
  have he := gibbs_star K (Y * Xᴴ) β hK
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at he
  rw [inner_perSite K β _ hK h,inner_perSite K β _ hK h,conjTranspose_conjTranspose,
    ← he,Complex.add_re,Complex.div_ofReal_re,Complex.div_ofReal_re,Complex.conj_re,symPair,
    Complex.div_ofNat_re,Complex.add_re]
  ring

theorem wave_norm_sq (hK : Kᴴ = K) (β : ℝ) (hL : 0 < L) (X : Matrix ι ι ℂ) :
    ‖wave K β L X‖^2 = (symPair K β X X).re / L := by
  rw [← wave_inner hK β hL,inner_self_eq_norm_sq_to_K]
  norm_cast

open scoped Matrix.Norms.L2Operator in
theorem wave_bound (hK : Kᴴ = K) (β : ℝ) (hL : 0 < L) (X : Matrix ι ι ℂ) :
    ‖wave K β L X‖ ≤ ‖X‖ / Real.sqrt L := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [wave_norm_sq hK β hL,div_pow,Real.sq_sqrt hL.le]
  apply div_le_div_of_nonneg_right _ hL.le
  have h := gibbs_square_le K Xᴴ β hK
  rw [conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] at h
  rw [symPair,Complex.div_ofNat_re,Complex.add_re]
  linarith [gibbs_square_le K X β hK]

end Weighted
end Kpz.ThermalTransport
