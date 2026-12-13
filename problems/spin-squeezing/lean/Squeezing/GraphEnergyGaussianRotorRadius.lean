module

public import Squeezing.GraphEnergyGaussianRotorCost
public import Squeezing.GraphEnergyGaussianGraphs

@[expose] public section

/-!
# Concentration of the laboratory spin at varying temperature

Changing inverse temperature by o(1) changes the free energy per site
by o(1). In particular the original, unscaled Gibbs state is still an
optimizing sequence at the limiting temperature. Its squared transverse
radius therefore concentrates at the limiting spontaneous moment.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology
variable {N : ℕ} {T : Mat N} {J Jz m β c b₀ : ℝ}
  {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b : ℕ → ℝ}

theorem thermal_discount (h : Regular T 0) (hm : Phase (β*J/2) m) (Jz b₀ : ℝ) :
    let d := gibbs_density (ferro_symm J Jz T) b₀
    N*(Layer.Thermal.pressure (β*J/2) m - |b₀-β| * (2*interactionCost J Jz)) ≤
      d.entropy + mean (base (xxz 0 J Jz T) b₀) (MeanField.coupling T (β*J/2) (β*Jz/2)) := by
  let H := xxz 0 J Jz T
  let ρ := base H b₀
  let σ := Mixed.state N (2*m) 0
  have d := gibbs_density (ferro_symm J Jz T) b₀
  obtain ⟨e,he⟩ := hm.product_trial h (β*Jz/2)
  change e.entropy + mean σ (MeanField.coupling T (β*J/2) (β*Jz/2)) = _ at he
  have hu : e.entropy ≤ b₀*mean σ H + ProductEnergy.logZ H b₀ := by
    obtain ⟨B,E,hE⟩ := eigenbasis _ (ferro_symm J Jz T)
    let : NeZero (2^N) := ⟨by positivity⟩
    rw [ProductEnergy.logZ_eq hE]
    exact e.variational hE b₀
  have hv : |(b₀-β)*(mean σ H-mean ρ H)| ≤ |b₀-β| * (2*interactionCost J Jz*N) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sub _ _).trans
    have hH : ‖H‖ ≤ interactionCost J Jz*N := (expansion h J Jz).norm
    linarith only [(MeanField.mean_norm e H).trans hH,(MeanField.mean_norm d H).trans hH]
  rw [pressure_id,score_eq,mean_scale] at hu
  rw [score_eq,mean_scale] at he
  dsimp only [H,ρ,σ] at he hu hv ⊢
  rw [score_eq,mean_scale]
  linarith only [hu,he,(abs_le.mp hv).2]

theorem optimal_temperature (hr : ∀ᶠ k in atTop, Regular (P k) 0)
    (hm : Phase (β*J/2) m) (hb : Tendsto b atTop (𝓝 β)) (Jz : ℝ) :
    MeanField.Optimal P (fun k => base (xxz 0 J Jz (P k)) (b k)) (β*J/2) (β*Jz/2) m := by
  intro ε hε
  have hh := (hb.sub_const β).abs.mul_const (2*interactionCost J Jz)
  rw [sub_self,abs_zero,zero_mul] at hh
  filter_upwards [hr,hh.eventually_lt_const hε] with k hk ht
  exact ⟨gibbs_density (ferro_symm J Jz (P k)) (b k),
    (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.le _) (Nat.cast_nonneg _)).trans
      (thermal_discount hk hm Jz (b k))⟩

theorem normalized_plane (hn : 0 < N) (hm : 0 < m) :
    star (Spin.plane N m)*Spin.plane N m - 1 =
      ((((m*N:ℝ)⁻¹)^2:ℝ):ℂ) • (radiusError N m - jz N) := by
  have ht : star (Spin.bare N) * Spin.bare N = planar N - jz N := by
    rw [Spin.bare_star]
    exact QuarticThermal.intensity N
  rw [Spin.plane,Radius.star_const,Complex.star_def,map_inv₀,
    Complex.conj_ofReal,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_smul,
    ht,Complex.ofReal_pow,Complex.ofReal_inv,←sq,radiusError,sub_right_comm (planar N),
    smul_sub _ (planar N-jz N),smul_smul]
  congr 1
  rw [show ((↑(m*N) : ℂ)⁻¹)^2 * (((N:ℝ)^2*m^2:ℝ):ℂ) = 1 by
      rw [←Complex.ofReal_inv,←Complex.ofReal_pow,←Complex.ofReal_mul,
        show (m*N:ℝ)⁻¹^2*((N:ℝ)^2*m^2) = 1 by field_simp,Complex.ofReal_one],one_smul]

theorem probe_bound (hn : 0 < N) (hm : 0 < m) (T : Mat N) (J Jz b₀ : ℝ) :
    let ρ := base (xxz 0 J Jz T) b₀
    (probe J Jz m T).radial b₀ ≤
      2/m^4*(mean ρ ((radiusError N m)^2)/N^4 + mean ρ ((jz N)^2)/N^4) := by
  have d := gibbs_density (ferro_symm J Jz T) b₀
  let ρ := base (xxz 0 J Jz T) b₀
  let X := radiusError N m
  let Y := jz N
  have hx : star X = X := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (radiusError_symm N m)
  have hy : star Y = Y := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (FieldGround.z_symmetric N)
  have ht : prepared ρ (X-Y)^2 ≤ 2*(mean ρ (X^2) + mean ρ (Y^2)) := by
    apply (pow_le_pow_left₀ prepared_nonneg (prepared_sub d.positive) 2).trans
    have hh := sq_nonneg (prepared ρ X-prepared ρ Y)
    have h₁ : prepared ρ X^2 = mean ρ (X^2) := by rw [prepared_sq d.positive,hx,sq]
    have h₂ : prepared ρ Y^2 = mean ρ (Y^2) := by rw [prepared_sq d.positive,hy,sq]
    linarith only [hh,h₁,h₂]
  let Z := star (Spin.plane N m)*Spin.plane N m - 1
  change gibbs (xxz 0 J Jz T) (star Z*Z) b₀ ≤ _
  rw [←base_mean (ferro_symm _ _ _),←prepared_sq d.positive]
  unfold Z
  rw [normalized_plane hn hm,prepared_smul d.positive,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),mul_pow]
  apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq
  dsimp only [X,Y,ρ]
  field_simp

theorem radius_limit (g : Diffuse P c) (hc : 0 < c) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun k => (probe J Jz m (P k)).radial (b k)) atTop (𝓝 0) := by
  have h := optimal_temperature g.regular hm hb Jz
  have hv : β*Jz/2 < β*J/2 := by linarith only [mul_lt_mul_of_pos_left hj hβ]
  have ht := h.radius_concentration g hm hc (by positivity) hv
  have hs := (h.charge_limit g hm (by positivity) hv).div_atTop ((tendsto_pow_atTop
    (by decide : (2:ℕ) ≠ 0)).comp g.sizes)
  have hu := (ht.add hs).const_mul (2/m^4)
  rw [add_zero,mul_zero] at hu
  apply squeeze_zero' (Eventually.of_forall fun k => Spin.rad_nonneg _ _) _ hu
  filter_upwards [g.growing.eventually (eventually_gt_atTop 0)] with k hk
  apply (probe_bound hk h₀ (P k) J Jz (b k)).trans_eq
  simp only [Function.comp_apply]
  ring

end Squeezing.GraphEnergy.Gaussian
