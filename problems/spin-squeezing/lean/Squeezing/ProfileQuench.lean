module

public import Squeezing.ShearNoise
public import Squeezing.ProfileContrast
public import Squeezing.AllTime

@[expose] public section

/-! # A spin witness for a smooth axial energy -/

noncomputable section
namespace Squeezing.RegularProfile
open ChainOperators Conjecture Exchange GuardHilbert ChargeWave Axial CollectiveTraces

variable {N : ℕ} {F : ℝ → ℝ} {b D t R g q : ℝ} {K : Op N}

/-- Convert a regression residual into a unit spin direction. -/
theorem from_residual (hN : 0<N) {ψ : Space N} (g A : ℝ)
    (hy : ∀ v w : ℝ, expval (transverse N v w) ψ = 0)
    (hx : (N:ℝ)/4 ≤ expval (jx N) ψ)
    (hr : ‖transverse N 1 (-g) ψ‖^2 ≤ A*N)
    (hq : 16*A ≤ q*(1+g^2)) : squeezeWitness ψ q := by
  have hn : 0 < (N:ℝ) := by positivity
  have hp : 0 < expval (jx N) ψ := lt_of_lt_of_le (by positivity) hx
  have h₁ : expval (jy N) ψ = 0 := hy 1 0
  have h₂ : expval (jz N) ψ = 0 := by rw [←PathQuench.transverse_z]; exact hy 0 1
  have ha : 0 ≤ A := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hr) hn
  have hq' : 0 ≤ q := nonneg_of_mul_nonneg_left ((show 0≤16*A by positivity).trans hq)
    (by positivity)
  simp only [squeezeWitness,h₁,h₂,zero_pow (by decide : 2≠0),add_zero,mul_zero]
  refine ⟨by positivity,0,unitScale g,-g*unitScale g,?_,by ring,?_⟩
  · rw [zero_pow (by decide : 2≠0),zero_add,unitScale,mul_pow,neg_sq,inv_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  have he : transverse N (unitScale g) (-g*unitScale g) ψ =
      (unitScale g:ℂ) • transverse N 1 (-g) ψ := by
    rw [HybridCasimir.transverse_split N (unitScale g) (-g*unitScale g),
      HybridCasimir.transverse_split N 1 (-g)]
    simp only [add_apply,smul_apply,smul_add,smul_smul,Complex.ofReal_mul,Complex.ofReal_one,
      mul_one,mul_comm ((-g:ℝ):ℂ) (unitScale g:ℂ)]
  rw [SpinLimit.zero_axis,SpinLimit.transverse_variance (hy ..),he,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,unitScale,inv_pow,Real.sq_sqrt (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : (0:ℝ)≤N/4) hx 2) hq')
  rw [←div_eq_inv_mul,←mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < 1+g^2)).2
  linarith only [mul_le_mul_of_nonneg_left hr hn.le,
    mul_le_mul_of_nonneg_right hq (sq_nonneg (N:ℝ))]

/-- Read out at t with shear g, retaining a lower bound on the entire
polarization history back to the initial product. -/
theorem readout (h : RegularProfile N F b D) (hN : 0<N) (hK : Rotational K)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g)
    (hc : g^3 ≤ N) (hsize : 6*(R+2*g)^2 ≤ N) (hq : 96*(3+R)^2 ≤ q*(1+g^2)) :
    let ψ s := Protection.schrodinger (K + profile N F) s (plusX N)
    squeezeWitness (ψ t) q ∧
      ∀ s ∈ Set.Icc 0 t, (N:ℝ)/2-3*(R+2*g)^2/2 ≤ expval (jx N) (ψ s) := by
  have hcomm := Rotational.commute_profile hK.z F
  dsimp only
  constructor
  · rw [hK.witness _ hcomm,evolution]
    refine from_residual hN g (6*(3+R)^2) (even_mean (h.symmetry t) N)
      ?_ (h.residual hN ht hR hT hg hc) (by linarith only [hq])
    exact le_trans (by linarith only [hsize]) (h.contrast hN ht hR hT hg)
  · intro s hs
    rw [hK.mean_x _ hcomm,evolution]
    have hbs := mul_le_mul_of_nonneg_left hs.2 h.nonneg
    rw [hg] at hbs
    have hpow := pow_le_pow_left₀
      (show 0 ≤ R+2*(b*s) from add_nonneg hR <| mul_nonneg (by norm_num) (mul_nonneg h.nonneg hs.1))
      (show R+2*(b*s) ≤ R+2*g by linarith only [hbs]) 2
    exact le_trans (by linarith only [hpow]) (h.contrast hN hs.1 hR
      ((mul_le_mul_of_nonneg_left hs.2 h.bound).trans hT) rfl)

theorem necessary (h : RegularProfile N F b D) (hN : 0<N) (hK : Rotational K)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g) (hc : g^3 ≤ N)
    (hw : squeezeWitness (Protection.schrodinger (K+profile N F) t (plusX N)) q) :
    1 ≤ q*(1+24*(3+R+g)^2) := by
  rw [hK.witness _ (Rotational.commute_profile hK.z _),evolution] at hw
  exact h.obstruction hN ht hR hT hg hc hw

end Squeezing.RegularProfile
