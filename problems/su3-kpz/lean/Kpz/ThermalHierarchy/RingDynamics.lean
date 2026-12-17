import Kpz.ThermalTransport.Weighted
import Kpz.ThermalHierarchy.ZeroAtom

/-!
# Conserved products in a finite Gibbs state

We use the ordinary Hilbert--Schmidt space for the Heisenberg group.
In the vector for an extensive observable the normalization includes the
number of sites, so that its squared norm is the Gibbs second moment
per site.
-/

noncomputable section

open Matrix Kpz.Singlet Kpz.Lax Kpz.ThermalState
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Kpz.ThermalTransport.Weighted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ)

def motion (t : ℝ) : EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => hsEquiv (evo H t (hsEquiv.symm v))
    map_add' := by intros; rw [map_add,evo_add,map_add]
    map_smul' := by intros; rw [map_smul,evo_smul,map_smul]; rfl }

theorem motion_hs (t : ℝ) (W : Matrix ι ι ℂ) :
    motion H t (hsEquiv W) = hsEquiv (evo H t W) := by
  change hsEquiv (evo H t (hsEquiv.symm (hsEquiv W))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem motion_group (hH : Hᴴ = H) : Inputs.UGroup (motion H) where
  zero := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨W,rfl⟩ := hsEquiv.surjective v
    rw [motion_hs,evo_zero_time,one_apply_eq_self]
  add s t := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨W,rfl⟩ := hsEquiv.surjective v
    rw [mul_apply_eq_comp,motion_hs,motion_hs,motion_hs,evo_evo]
  adj t := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨W,rfl⟩ := hsEquiv.surjective v
    apply ext_inner_right ℂ
    intro u
    obtain ⟨X,rfl⟩ := hsEquiv.surjective u
    rw [ContinuousLinearMap.adjoint_inner_left,motion_hs,motion_hs,inner_hsEquiv,
      inner_hsEquiv,evo_conjTranspose hH,← trace_evo H t (evo H (-t) Wᴴ * X),
      evo_mul,evo_evo,add_neg_cancel,evo_zero_time]
  cont v := by
    obtain ⟨W,rfl⟩ := hsEquiv.surjective v
    simp_rw [motion_hs]
    exact (hsEquiv.toLinearMap.continuous_of_finiteDimensional).comp
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_evo H W t).continuousAt)

variable (β L : ℝ)

def perSite (W : Matrix ι ι ℂ) :=
  ((Real.sqrt (L * (partition H β).re) : ℂ)⁻¹) • rep H β W

theorem motion_perSite (W : Matrix ι ι ℂ) (t : ℝ) :
    motion H t (perSite H β L W) = perSite H β L (evo H t W) := by
  rw [perSite,perSite,map_smul]
  change _ • motion H t (hsEquiv (W * weight H (β/2))) =
    _ • hsEquiv (evo H t W * weight H (β/2))
  rw [motion_hs,evo_mul,evo_of_commute (commute_weight H _ (Commute.refl H)).symm]

variable [Nonempty ι]

theorem inner_perSite (hH : Hᴴ = H) (hL : 0 < L) (X Y : Matrix ι ι ℂ) :
    ⟪perSite H β L X, perSite H β L Y⟫_ℂ = gibbs H β (Xᴴ * Y) / L := by
  have hp := partition_pos H β hH
  rw [perSite,perSite,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,
    ← mul_assoc,← pow_two,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),
    Complex.ofReal_mul,gibbs_inner _ _ _ _ hH]
  change _ * ⟪hsEquiv (X * weight H (β/2)), hsEquiv (Y * weight H (β/2))⟫_ℂ = _
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem norm_perSite (hH : Hᴴ = H) (hL : 0 < L) (X : Matrix ι ι ℂ) :
    ‖perSite H β L X‖^2 = (gibbs H β (Xᴴ * X)).re / L := by
  rw [← Complex.div_ofReal_re,← inner_perSite H β L hH hL,inner_self_eq_norm_sq_to_K]
  norm_cast

end Kpz.ThermalTransport.Weighted

namespace Kpz.ThermalHierarchy

open Kpz.ThermalTransport Weighted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H Q R J : Matrix ι ι ℂ} {β L : ℝ}

omit [DecidableEq ι] [Nonempty ι] in
theorem product_hermitian (hq : Qᴴ = Q) (hr : Rᴴ = R) (hqr : Commute Q R) :
    (Q*R)ᴴ = Q*R := by
  rw [Matrix.conjTranspose_mul,hq,hr,hqr.eq]

/-- Both fourth moments may be of order L². After normalizing a conserved
product by the square root of the length, its squared norm is O(L). -/
theorem product_bound (hH : Hᴴ = H) (hq : Qᴴ = Q) (hr : Rᴴ = R) (hqr : Commute Q R)
    {B : ℝ} (hL : 0 < L)
    (h₁ : (gibbs H β (Q^4)).re ≤ B*L^2) (h₂ : (gibbs H β (R^4)).re ≤ B*L^2) :
    ‖perSite H β L (Q*R)‖^2 ≤ B * L := by
  have hc (W : Matrix ι ι ℂ) (hw : Wᴴ = W) : (W^2)ᴴ * W^2 = W^4 := by
    rw [Matrix.conjTranspose_pow,hw,← pow_add]
  have hp : 0 ≤ (gibbs H β (R^4)).re := by
    rw [← hc R hr]
    exact gibbs_nonneg _ _ _ hH
  have h := gibbs_cauchy H (Q^2) (R^2) β hH
  rw [hc Q hq,hc R hr,Matrix.conjTranspose_pow,hq,← hqr.mul_pow] at h
  have hb := h.trans (mul_le_mul h₁ h₂ hp (hp.trans h₂))
  rw [← sq] at hb
  rw [norm_perSite _ _ _ hH hL,product_hermitian hq hr hqr,← sq,
    div_le_iff₀ hL,mul_assoc,← sq]
  exact (Complex.re_le_norm _).trans (le_of_sq_le_sq hb (hp.trans h₂))

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {E : Equilibrium F} (A : Charge E)

/-- A comparison of a finite Gibbs trace with the infinite-chain moment.
Q is the total spin, R the centered successor of the Gibbs Hamiltonian
and J the total current. -/
theorem ring_bound (hH : Hᴴ = H) (hq : Qᴴ = Q) (hr : Rᴴ = R) (hj : Jᴴ = J)
    (hc : Commute H Q) (hd : Commute H R) (hqr : Commute Q R)
    {a B t ε : ℝ} (hL : 0 < L) (hB : 0 < B)
    (h₁ : (gibbs H β (Q^4)).re ≤ B*L^2) (h₂ : (gibbs H β (R^4)).re ≤ B*L^2)
    (ha : 0 ≤ a) (hover : a ≤ (gibbs H β (Q*R*J)).re / L)
    (ht : 0 ≤ t)
    (hcomp : ∀ s ∈ Set.Icc 0 t, (gibbs H β (J * evo H s J)).re / L ≤
      (E.phi A.j A.j 0 s).re + ε) :
    (a^2 / (B * L) - ε) * t^2 ≤ A.correlation.moment 2 t * A.correlation.χ := by
  apply compare_atom A (motion_group H hH) (w := perSite H β L (Q*R))
    (j := perSite H β L J) _ _ (mul_pos hB hL)
    (product_bound hH hq hr hqr hL h₁ h₂) ht
  · intro s hs
    rw [motion_perSite,inner_perSite _ _ _ hH hL,hj,Complex.div_ofReal_re]
    exact hcomp s hs
  · intro s
    rw [motion_perSite,evo_of_commute (hc.mul_right hd)]
  · apply pow_le_pow_left₀ ha
    rw [inner_perSite _ _ _ hH hL,product_hermitian hq hr hqr]
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.div_ofReal_re]
    exact hover

end Kpz.ThermalHierarchy
