module

public import Squeezing.GraphEnergyMeanCrossing

@[expose] public section

/-!
# Entropy and energy on a common variational level

A product at the self-consistent polarization attains the limiting
pressure. Every state with at least this entropy and at most this
energy therefore attains it too. This includes both states on the
unitary orbit and the energy-matched Gibbs state.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter GraphDynamics GibbsSymmetry Layer.Thermal
open scoped Topology

def spinEntropy (p : ℝ) :=
  Real.log (2*Real.cosh (Real.artanh p)) - Real.artanh p*p

variable {N : ℕ} {p β J Jz c m : ℝ} {U H ρ : Op N}

theorem spinEntropy_abs (hp : |p| < 1) : spinEntropy |p| = spinEntropy p := by
  rcases le_total 0 p with h|h
  · rw [abs_of_nonneg h]
  have ha : Real.artanh (-p) = -Real.artanh p := by
    rw [←Real.artanh_tanh (-Real.artanh p),Real.tanh_neg,
      Real.tanh_artanh (show p ∈ Set.Ioo (-1) 1 from abs_lt.mp hp)]
  rw [abs_of_nonpos h,spinEntropy,spinEntropy,ha,Real.cosh_neg,neg_mul_neg]

theorem spinEntropy_continuous (hp : |p| < 1) : ContinuousAt spinEntropy p := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hp
  have h₁ : 0 < 1 + p := by linarith only [hl]
  have h₂ : 0 < 1 - p := by linarith only [hu]
  have h : ContinuousAt Real.artanh p := by
    unfold Real.artanh
    exact (((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) h₂.ne').sqrt).log (by
        exact (Real.sqrt_pos_of_pos (div_pos h₁ h₂)).ne')
  unfold spinEntropy
  exact ((continuousAt_const.mul (Real.continuous_cosh.continuousAt.comp h)).log
    (mul_pos (by norm_num : (0:ℝ)<2) (Real.cosh_pos _)).ne').sub (h.mul continuousAt_id)

theorem Phase.entropy_eq {u : ℝ} (hm : Phase u m) :
    spinEntropy (2*m) + u*m^2 = pressure u m := by
  have ha : Real.artanh (2*m) = u*m := by rw [←hm.fixed,Real.artanh_tanh]
  rw [spinEntropy,ha,pressure]
  ring

theorem product_entropy_at (N : ℕ) (hp : |p| < 1) :
    ∃ d : Density (Mixed.state N p 0), d.entropy = N*spinEntropy |p| := by
  rw [spinEntropy_abs hp]
  have hh : ∀ h, ∃ d : Density (Mixed.state N (Real.tanh h) 0),
      d.entropy = N*spinEntropy (Real.tanh h) := by
    intro h
    exact ⟨(product_frame N h).density,by rw [product_entropy,spinEntropy,Real.artanh_tanh]⟩
  simpa only [Real.tanh_artanh (show p ∈ Set.Ioo (-1) 1 from abs_lt.mp hp)] using
    hh (Real.artanh p)

theorem orbit_entropy (hu : U ∈ unitary (Op N)) (hp : |p| < 1) :
    ∃ d : Density (evolve U (Mixed.state N p 0)), d.entropy = N*spinEntropy |p| := by
  rw [spinEntropy_abs hp]
  have hh : ∀ h, ∃ d : Density (evolve U (Mixed.state N (Real.tanh h) 0)),
      d.entropy = N*spinEntropy (Real.tanh h) := by
    intro h
    exact ⟨((product_frame N h).transport hu).density,by
      rw [transported_entropy (product_frame N h) hu,product_entropy,spinEntropy,Real.artanh_tanh]⟩
  simpa only [Real.tanh_artanh (show p ∈ Set.Ioo (-1) 1 from abs_lt.mp hp)] using
    hh (Real.artanh p)

theorem orbit_energy (hu : U ∈ unitary (Op N)) (hc : Commute U H) (ρ : Op N) :
    mean (evolve U ρ) H = mean ρ H := by
  rw [mean,mean,evolve,mul_assoc U ρ,mul_assoc U,cyclic U,mul_assoc,mul_assoc,←hc.eq,
    ←mul_assoc (star U),(Unitary.mem_iff.mp hu).1,one_mul]

theorem gibbs_entropy_floor (hs : H.toLinearMap.IsSymmetric) (hp : |p| < 1)
    (he : gibbs H H β = mean (Mixed.state N p 0) H) :
    N*spinEntropy |p| ≤ (gibbs_density hs β).entropy := by
  obtain ⟨b,E,hb⟩ := eigenbasis H hs
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨d,hd⟩ := product_entropy_at N hp
  rw [←hd,gibbs_entropy hs hb,he]
  exact d.variational hb β

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {σ : ∀ k, Op (n k)} {r γ : ℕ → ℝ}

theorem product_objective (hm : Phase (β*J/2) m)
    (hr : Tendsto (fun k => |r k|) atTop (𝓝 (2*m))) :
    Tendsto (fun k => spinEntropy |r k| + β*J*(r k)^2/8)
      atTop (𝓝 (pressure (β*J/2) m)) := by
  have hp : |2*m| < 1 := by
    rw [abs_of_nonneg (by linarith only [hm.bounds.1] : 0 ≤ 2*m)]
    linarith only [hm.bounds.2]
  have hh := ((spinEntropy_continuous hp).tendsto.comp hr).add (((hr.pow 2).const_mul (β*J)).div_const 8)
  rw [show β*J*(2*m)^2/8 = β*J/2*m^2 by ring,hm.entropy_eq] at hh
  simpa only [Function.comp_def,sq_abs] using hh

theorem Diffuse.optimal_of_level (g : Diffuse P c) (hm : Phase (β*J/2) m)
    (hβ : 0 ≤ β) (hr : Tendsto (fun k => |r k|) atTop (𝓝 (2*m)))
    (hs : ∀ᶠ k in atTop, ∃ d : Density (σ k),
      n k*spinEntropy |r k| ≤ d.entropy ∧
      mean (σ k) (xxz 0 J Jz (P k)) ≤ mean (Mixed.state (n k) (r k) 0) (xxz 0 J Jz (P k))) :
    Optimal P σ (β*J/2) (β*Jz/2) m := by
  intro ε hε
  filter_upwards [g.regular,hs,(product_objective hm hr).eventually_const_lt
    (sub_lt_self _ hε)] with k hk hσ ho
  obtain ⟨d,hd,he⟩ := hσ
  refine ⟨d,?_⟩
  rw [product_energy hk] at he
  rw [score_eq,mean_scale]
  linarith only [hd,mul_le_mul_of_nonneg_left he hβ,
    mul_le_mul_of_nonneg_left ho.le (Nat.cast_nonneg (α:=ℝ) (n k))]

theorem Phase.product_interior {u : ℝ} (hm : Phase u m)
    (hr : Tendsto (fun k => |r k|) atTop (𝓝 (2*m))) :
    ∀ᶠ k in atTop, |r k| < 1 :=
  hr.eventually_lt_const (by linarith only [hm.bounds.2])

theorem Diffuse.optimal_orbit {U : ∀ k, Op (n k)} (g : Diffuse P c)
    (hm : Phase (β*J/2) m) (hβ : 0 ≤ β)
    (hr : Tendsto (fun k => |r k|) atTop (𝓝 (2*m)))
    (hu : ∀ᶠ k in atTop, U k ∈ unitary (Op (n k)))
    (hc : ∀ᶠ k in atTop, Commute (U k) (xxz 0 J Jz (P k))) :
    Optimal P (fun k => evolve (U k) (Mixed.state (n k) (r k) 0)) (β*J/2) (β*Jz/2) m := by
  apply g.optimal_of_level hm hβ hr
  filter_upwards [hm.product_interior hr,hu,hc] with k hp hk h
  obtain ⟨d,hd⟩ := orbit_entropy hk hp
  exact ⟨d,hd.ge,(orbit_energy hk h _).le⟩

theorem Diffuse.optimal_matched (g : Diffuse P c) (hm : Phase (β*J/2) m)
    (hβ : 0 ≤ β) (hr : Tendsto (fun k => |r k|) atTop (𝓝 (2*m)))
    (he : ∀ᶠ k in atTop, gibbs (xxz 0 J Jz (P k)) (xxz 0 J Jz (P k)) (γ k) =
      mean (Mixed.state (n k) (r k) 0) (xxz 0 J Jz (P k))) :
    Optimal P (fun k => base (xxz 0 J Jz (P k)) (γ k)) (β*J/2) (β*Jz/2) m := by
  apply g.optimal_of_level hm hβ hr
  filter_upwards [hm.product_interior hr,he] with k hp hk
  refine ⟨gibbs_density (ferro_symm _ _ _) _,gibbs_entropy_floor (ferro_symm _ _ _) hp hk,?_⟩
  rw [base_mean (ferro_symm _ _ _),hk]

end Squeezing.GraphEnergy.MeanField
