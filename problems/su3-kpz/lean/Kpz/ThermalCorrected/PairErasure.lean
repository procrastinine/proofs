import Kpz.ThermalCorrected.RowProbe

/-!
# Ordinary Gibbs estimates at opposite momenta

An imaginary-time average need not preserve adjoints. We may
choose independent primitives for the two waves in the thermal
Hilbert space, since only the incoming waves have to be adjoints
of each other. This removes any estimate on the adjoint of an
imaginary-time error.
-/

noncomputable section

open Matrix MeasureTheory Filter Set Kpz.ThermalCurrent Kpz.ThermalState Kpz.Singlet Kpz.Lax
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

open timeSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ} {β L : ℝ}

open FiniteRow

namespace Weighted

def dualWave (K : M ι) (β L : ℝ) : M ι × M ι →ₗ[ℝ] waveSpace ι where
  toFun X := WithLp.toLp 2 (perSite K β (2*L) X.1,perSite K β (2*L) X.2)
  map_add' X Y := by simp [perSite,smul_add];rfl
  map_smul' c X := by
    simp only [RingHom.id_apply,← Complex.coe_smul,perSite,Prod.smul_fst,Prod.smul_snd,map_smul,
      smul_comm ((Real.sqrt _:ℂ)⁻¹)]
    rfl

theorem dual_motion (hc : Commute H K) (β L t : ℝ) (X Y : M ι) :
    waveMotion H t (dualWave K β L (X,Y)) =
      dualWave K β L (evo H t X,evo H t Y) := by
  rw [waveMotion,pair_apply]
  change WithLp.toLp 2 (motion H t (perSite K β (2*L) X),
    motion H t (perSite K β (2*L) Y)) = WithLp.toLp 2
      (perSite K β (2*L) (evo H t X),perSite K β (2*L) (evo H t Y))
  rw [motion_other hc,motion_other hc]

open scoped Matrix.Norms.Frobenius in
theorem dual_derivative (hc : Commute H K) (β L : ℝ) (X Y : M ι) (t : ℝ) :
    HasDerivAt (fun u => waveMotion H u (dualWave K β L (X,Y)))
      (waveMotion H t (dualWave K β L (spinDeriv H X,spinDeriv H Y))) t := by
  simp_rw [dual_motion hc]
  exact (dualWave K β L).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_evo H X t).prodMk (hasDerivAt_evo H Y t))

variable [Nonempty ι]

theorem dual_norm_sq (hK : Kᴴ = K) (β : ℝ) (hL : 0 < L) (X Y : M ι) :
    ‖dualWave K β L (X,Y)‖^2 =
      ((gibbs K β (Xᴴ*X)).re + (gibbs K β (Yᴴ*Y)).re) / 2 / L := by
  have he : 0 < 2*L := by positivity
  have hx (x : waveSpace ι) : ‖x‖^2 = (⟪x,x⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hx,WithLp.prod_inner_apply]
  change (⟪perSite K β (2*L) X,perSite K β (2*L) X⟫_ℂ +
    ⟪perSite K β (2*L) Y,perSite K β (2*L) Y⟫_ℂ).re = _
  rw [inner_perSite K β _ hK he,inner_perSite K β _ hK he,Complex.add_re,
    Complex.div_ofReal_re,Complex.div_ofReal_re]
  ring

theorem dual_bound {A : ℝ} (hK : Kᴴ = K) (β : ℝ) (hL : 0 < L) (X Y : M ι)
    (hA : 0 ≤ A) (hx : (gibbs K β (Xᴴ*X)).re / L ≤ A^2)
    (hy : (gibbs K β (Yᴴ*Y)).re / L ≤ A^2) :
    ‖dualWave K β L (X,Y)‖ ≤ A := by
  apply le_of_sq_le_sq _ hA
  rw [dual_norm_sq hK β hL,div_right_comm,add_div]
  linarith

open scoped Matrix.Norms.L2Operator in
theorem dual_op {A : ℝ} (hK : Kᴴ = K) (β : ℝ) (hL : 0 < L) (X Y : M ι)
    (hA : 0 ≤ A) (hx : ‖X‖ ≤ A * Real.sqrt L) (hy : ‖Y‖ ≤ A * Real.sqrt L) :
    ‖dualWave K β L (X,Y)‖ ≤ A := by
  apply dual_bound hK β hL X Y hA
  · rw [div_le_iff₀ hL,← Real.sq_sqrt hL.le,← mul_pow]
    exact (gibbs_square_le K X β hK).trans (by gcongr)
  · rw [div_le_iff₀ hL,← Real.sq_sqrt hL.le,← mul_pow]
    exact (gibbs_square_le K Y β hK).trans (by gcongr)

end Weighted
open Weighted
open scoped Matrix.Norms.L2Operator
namespace FiniteRow

variable [Nonempty ι] {T D : ℝ} {J : M ι}

def side (J : M ι) (b : Bool) : M ι := if b then Jᴴ else J

theorem erasure_pair {k : ℝ} {X : Spectrum} (F : Realization (X.I k)) (ε : ℝ)
    (hD : 0 ≤ D) (hH : Hᴴ = H) (hK : Kᴴ = K) (hc : Commute H K) (hL : 0 < L)
    (hi : Signal (X.I k) T D L β H K J) (B Z : Bool → M ι)
    (he : ∀ b, ‖spinDeriv H (B b) - (Z b-side J b)‖ ≤ D/T * Real.sqrt L)
    (hb : ∀ b, (gibbs K β ((B b)ᴴ * B b)).re / L ≤ (D*T^(2/3+ε))^2)
    (hz : ∀ b, (gibbs K β ((Z b)ᴴ * Z b)).re / L ≤ (D*T^(-1/3+ε))^2) (ht : 0 < T) :
    ∃ (R : Probe F T D) (W : Transported R), ‖W.b‖ ≤ D*T^(2/3+ε) ∧ ‖W.z‖ ≤ D*T^(-1/3+ε) := by
  let P := dualWave K β L
  let R := hi.probe F hH hK hc hL
  have h₀ : ‖P (spinDeriv H (B false),spinDeriv H (B true)) -
      (P (Z false,Z true) - P (J,Jᴴ))‖ ≤ D/T := by
    rw [← map_sub,← map_sub]
    exact dual_op hK β hL _ _ (by positivity) (he false) (he true)
  let W : Transported R :=
    { b := P (B false,B true)
      z := P (Z false,Z true)
      y := P (spinDeriv H (B false),spinDeriv H (B true))
      derivative := dual_derivative hc β L _ _
      error := h₀ }
  exact ⟨R,W,dual_bound hK β hL _ _ (by positivity) (hb false) (hb true),
    dual_bound hK β hL _ _ (by positivity) (hz false) (hz true)⟩

end FiniteRow
end Kpz.ThermalTransport

