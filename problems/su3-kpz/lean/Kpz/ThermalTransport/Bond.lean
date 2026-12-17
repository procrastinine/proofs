import Kpz.ThermalTransport.Density
import Kpz.ThermalState.Invariance
import Kpz.ThermalState.Coercivity

/-!
# Spin transport for an invariant bond in the Gibbs representation

Finite open-chain correlations determine both the spin susceptibility
and the normalization of the current measure. Rotational invariance
removes the spin means, so the static limit used for the ordered-pair
overlap agrees with the connected covariance of the thermal Hilbert
space. Coercivity supplies the strict positivity required for division
by the susceptibility.
-/

noncomputable section

open Kpz.Setting Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.ThermalState
open Matrix Filter
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {N d : ℕ} [NeZero d] {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {η : Bond d} {h : Two d} {β : ℝ} {C : ℝ → ℤ → ℝ}

theorem inBox_spin (n : ℕ) (q : One d) :
    inBox n 0 (spinDensity q) = loc (middle n).castSucc q := by
  change toMat (0-(n+1:ℤ)) (edges n+1) (qv q 0) = _
  rw [toMat_qv (by omega) (by unfold edges; push_cast; omega)]
  congr 1
  apply Fin.ext
  simp only [Fin.val_castSucc,middle]
  omega

theorem inBox_spin_at (q : One d) (x : ℤ) (n : ℕ) (hn : x.natAbs ≤ n) :
    ∃ j : Fin (edges n+1), offset (middle n).castSucc j = x ∧
      inBox n 0 (translate x (spinDensity q)) = loc j q := by
  change ∃ j : Fin (edges n+1), _ ∧
    toMat (0-(n+1:ℤ)) (edges n+1) (Sh x (qv q 0)) = _
  rw [Sh_qv,zero_add,toMat_qv (by omega) (by unfold edges; push_cast; omega)]
  refine ⟨_,?_,rfl⟩
  simp only [offset,Fin.val_castSucc,middle]
  omega

namespace GibbsLimit

variable (G : GibbsLimit η β)

theorem static_act (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ)
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) (x : ℤ) :
    G.Q (spinDensity (V.act v)) (translate x (spinDensity (V.act v))) = (C β x : ℂ) := by
  obtain ⟨K,ρ,E⟩ := hstat |β|
  apply tendsto_nhds_unique (G.converges _ _ 0)
  have hz : Tendsto (fun n : ℕ => K * ρ^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one E.rho_nonneg E.rho_lt_one).const_mul K
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  obtain ⟨j,hj,hx⟩ := inBox_spin_at (V.act v) x n hn
  have hl : innerLeft n ≤ (middle n).castSucc := by
    simp only [Fin.le_def,innerLeft,margin,Fin.val_castSucc,middle]; omega
  have hr : (middle n).castSucc ≤ innerRight n := by
    simp only [Fin.le_def,innerRight,margin,edges,Fin.val_castSucc,middle]; omega
  rw [hx,inBox_spin,covariance,connected,conjTranspose_loc,V.act_herm]
  have hm : gibbs (chainH η n) β (loc (middle n).castSucc (V.act v)) = 0 :=
    gibbs_loc_act he hi _ _ _ _
  rw [hm,zero_mul,sub_zero,← hj]
  exact E.pair β le_rfl n _ j hl hr

theorem susceptibility_act (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ)
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) :
    G.susceptibility (V.act v) = spatialSum C β := by
  unfold susceptibility spatialSum
  exact tsum_congr fun x => by rw [G.static_act he hi v hstat,Complex.ofReal_re]

theorem susceptibility_pos (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ)
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) (hv : V.act v ≠ 0) :
    0 < G.susceptibility (V.act v) := by
  rw [G.susceptibility_act he hi v hstat]
  exact spatialSum_pos hstat hv β

/-- The concrete zero-field conserved spin in any nontrivially
represented Lie direction. -/
def spinCharge (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ)
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) (hv : V.act v ≠ 0) :
    Charge G.equilibrium :=
  G.charge (V.act v) (invariant_conserves he hi v) (G.susceptibility_pos he hi v hstat hv)

theorem spinCharge_static (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ)
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) (hv : V.act v ≠ 0) (x : ℤ) :
    (G.spinCharge he hi v hstat hv).correlation.C 0 x = C β x := by
  rw [Charge.static]
  change (⟪G.form.embed (spinDensity (V.act v)),G.form.T x (G.form.embed (spinDensity (V.act v)))⟫_ℂ).re = _
  rw [G.form.T_embed,G.inner_embed,G.static_act he hi v hstat,Complex.ofReal_re]

end GibbsLimit
end Kpz.ThermalTransport
