module

public import Squeezing.GraphEnergyMeanFinite

@[expose] public section

/-!
# The inverse temperature selected by product energy

The Gibbs energy is monotone at every finite size. Its thermodynamic
limit is strictly decreasing on the ordered interval. Consequently
even a subextensive error in the energy selects a unique limiting
temperature whenever the limiting polarization lies in (0,1).
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter GraphDynamics
open scoped Topology

def inverseTemp (J p : ℝ) := 4*Real.artanh p/(J*p)

variable {J Jz c β m p : ℝ}

theorem inverseTemp_pos (hJ : 0 < J) (hp : 0 < p) (hp' : p < 1) :
    0 < inverseTemp J p := by
  have h := Real.artanh_pos ⟨hp,hp'⟩
  unfold inverseTemp
  positivity

theorem inverseTemp_phase (hJ : 0 < J) (hp : 0 < p) (hp' : p < 1) :
    Phase (inverseTemp J p*J/2) (p/2) := by
  refine Or.inl ⟨half_pos (mul_pos (inverseTemp_pos hJ hp hp') hJ),half_pos hp,?_⟩
  rw [show inverseTemp J p*J/2*(p/2) = Real.artanh p by unfold inverseTemp; field_simp; ring,
    Real.tanh_artanh (show p ∈ Set.Ioo (-1) 1 from ⟨by linarith only [hp],hp'⟩)]
  ring

theorem inverseTemp_ordered (hJ : 0 < J) (hp : 0 < p) (hp' : p < 1) :
    4 < inverseTemp J p*J := by
  linarith only [(inverseTemp_phase hJ hp hp').ordered_iff.mp (half_pos hp)]

theorem Phase.radius_lt {u v r : ℝ} (h : Phase u m) (h' : Phase v r)
    (huv : u < v) (hr : 0 < r) : m < r := by
  rcases h' with h'|h'
  · rcases h with h|h
    · exact h.comparison h' huv
    rw [h.2.2]
    exact hr
  exact absurd h'.2.2 hr.ne'

theorem Phase.energy_lt {v r : ℝ} (h : Phase (β*J/2) m) (h' : Phase (v*J/2) r)
    (hJ : 0 < J) (hb : β < v) (hr : 0 < r) : -J*r^2/2 < -J*m^2/2 := by
  have hs := h.radius_lt h' (by linarith only [mul_lt_mul_of_pos_right hb hJ]) hr
  linarith only [mul_lt_mul_of_pos_left ((sq_lt_sq₀ h.bounds.1 h'.bounds.1).mpr hs) hJ]

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {γ r : ℕ → ℝ}

def energyAt (P : ∀ k, Mat (n k)) (J Jz : ℝ) (γ : ℕ → ℝ) (k : ℕ) :=
  gibbs (xxz 0 J Jz (P k)) (xxz 0 J Jz (P k)) (γ k) / n k

theorem cold_of_energy {k : ℕ} {δ : ℕ → ℝ}
    (h : energyAt P J Jz γ k < energyAt P J Jz δ k) : δ k < γ k := by
  by_contra! hh
  exact h.not_ge (div_le_div_of_nonneg_right (energy_antitone (ferro_symm _ _ _) hh)
    (Nat.cast_nonneg _))

namespace Diffuse
variable (g : Diffuse P c)
include g

theorem temperature_of_energy (hm : Phase (β*J/2) m) (hβ : 0 < β) (hm' : 0 < m)
    (hz : 0 ≤ Jz) (hj : Jz ≤ J) (hJ : 0 < J)
    (he : Tendsto (energyAt P J Jz γ) atTop (𝓝 (-J*m^2/2))) :
    Tendsto γ atTop (𝓝 β) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha hβ)
    obtain ⟨hab,hb₀⟩ := max_lt_iff.mp hb
    obtain ⟨r,hr⟩ := phase_exists (half_pos (mul_pos hb₀ hJ))
    have ht : Tendsto (energyAt P J Jz (fun _ => b)) atTop (𝓝 (-J*r^2/2)) :=
      g.energy hr hb₀ hz hj
    filter_upwards [he.eventually_lt ht (hr.energy_lt hm hJ hb' hm')] with k hk
    exact hab.trans (cold_of_energy hk)
  intro b hb
  have hb₀ := hβ.trans hb
  obtain ⟨r,hr⟩ := phase_exists (half_pos (mul_pos hb₀ hJ))
  have ht : Tendsto (energyAt P J Jz (fun _ => b)) atTop (𝓝 (-J*r^2/2)) :=
    g.energy hr hb₀ hz hj
  have hu := hr.ordered_iff.mpr ((hm.ordered_iff.mp hm').trans
    (by linarith only [mul_lt_mul_of_pos_right hb hJ]))
  filter_upwards [ht.eventually_lt he (hm.energy_lt hr hJ hb hu)] with k hk
  exact cold_of_energy hk
theorem energy_of_match (hr : Tendsto (fun k => |r k|) atTop (𝓝 p))
    (he : Tendsto (fun k => (mean (Mixed.state (n k) (r k) 0) (xxz 0 J Jz (P k)) -
      gibbs (xxz 0 J Jz (P k)) (xxz 0 J Jz (P k)) (γ k))/n k) atTop (𝓝 0)) :
    Tendsto (energyAt P J Jz γ) atTop (𝓝 (-J*(p/2)^2/2)) := by
  have h := ((((hr.div_const 2).pow 2).const_mul (-J)).div_const 2).sub he
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [g.regular,g.sizes.eventually (eventually_gt_atTop 0)] with k hk hn
  rw [product_energy hk,div_pow,sq_abs,energyAt]
  field_simp
  ring

theorem approximate_temperature (hp : 0 < p) (hp' : p < 1)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hr : Tendsto (fun k => |r k|) atTop (𝓝 p))
    (he : Tendsto (fun k => (mean (Mixed.state (n k) (r k) 0) (xxz 0 J Jz (P k)) -
      gibbs (xxz 0 J Jz (P k)) (xxz 0 J Jz (P k)) (γ k))/n k) atTop (𝓝 0)) :
    Tendsto γ atTop (𝓝 (inverseTemp J p)) :=
  g.temperature_of_energy (inverseTemp_phase (hz.trans_lt hj) hp hp')
    (inverseTemp_pos (hz.trans_lt hj) hp hp') (half_pos hp) hz hj.le (hz.trans_lt hj)
    (g.energy_of_match hr he)

theorem vanishing_temperature (hz : 0 ≤ Jz) (hj : Jz < J)
    (hr : Tendsto (fun k => |r k|) atTop (𝓝 1))
    (he : Tendsto (fun k => (mean (Mixed.state (n k) (r k) 0) (xxz 0 J Jz (P k)) -
      gibbs (xxz 0 J Jz (P k)) (xxz 0 J Jz (P k)) (γ k))/n k) atTop (𝓝 0)) :
    Tendsto γ atTop atTop := by
  have hJ := hz.trans_lt hj
  have ht := g.energy_of_match hr he
  refine tendsto_atTop.mpr fun b => ?_
  let a := max b 1
  have ha : 0 < a := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨m,hm⟩ := phase_exists (half_pos (mul_pos ha hJ))
  have hu : Tendsto (energyAt P J Jz (fun _ => a)) atTop (𝓝 (-J*m^2/2)) :=
    g.energy hm ha hz hj.le
  have hl : -J*(1/2)^2/2 < -J*m^2/2 := by
    have hs := (sq_lt_sq₀ hm.bounds.1 (by norm_num : (0:ℝ)≤1/2)).mpr hm.bounds.2
    linarith only [mul_lt_mul_of_pos_left hs hJ]
  filter_upwards [ht.eventually_lt hu hl] with k hk
  exact (le_max_left _ _).trans (cold_of_energy hk).le

theorem vanishing_polarization (hz : 0 ≤ Jz) (hj : Jz < J)
    (hr : Tendsto (fun k => |r k|) atTop (𝓝 0))
    (he : Tendsto (fun k => (mean (Mixed.state (n k) (r k) 0) (xxz 0 J Jz (P k)) -
      gibbs (xxz 0 J Jz (P k)) (xxz 0 J Jz (P k)) (γ k))/n k) atTop (𝓝 0))
    {b : ℝ} (hb : 4 < b*J) : ∀ᶠ k in atTop, γ k < b := by
  have hJ := hz.trans_lt hj
  have ht := g.energy_of_match hr he
  have ha := pos_of_mul_pos_left (show 0 < b*J by linarith only [hb]) hJ.le
  obtain ⟨m,hm⟩ := phase_exists (half_pos (mul_pos ha hJ))
  have hu : Tendsto (energyAt P J Jz (fun _ => b)) atTop (𝓝 (-J*m^2/2)) :=
    g.energy hm ha hz hj.le
  have hm' := hm.ordered_iff.mpr (by linarith only [hb])
  have hl : -J*m^2/2 < -J*(0/2)^2/2 := by
    linarith only [mul_pos hJ (sq_pos_of_pos hm')]
  filter_upwards [hu.eventually_lt ht hl] with k hk
  exact cold_of_energy hk


end Diffuse

/-- The unique inverse temperature with this product energy, where it exists. -/
def matchingBeta {N : ℕ} (P : Mat N) (J Jz p : ℝ) :=
  Classical.epsilon fun β => 0 < β ∧ gibbs (xxz 0 J Jz P) (xxz 0 J Jz P) β =
    mean (Mixed.state N p 0) (xxz 0 J Jz P)

theorem matchingBeta_spec {N : ℕ} {P : Mat N} (h : Regular P c) (hn : 0 < N)
    (hJ : 0 < J) (hj : Jz < J) (h₀ : p ≠ 0) (h₁ : |p| ≤ 1) :
    0 < matchingBeta P J Jz p ∧
      ∀ β, (0 < β ∧ gibbs (xxz 0 J Jz P) (xxz 0 J Jz P) β =
        mean (Mixed.state N p 0) (xxz 0 J Jz P)) ↔ β = matchingBeta P J Jz p := by
  have hc := finite_crossing h hn hJ hj h₀ h₁
  have he := Classical.epsilon_spec hc.exists
  refine ⟨he.1,fun β => ⟨fun hβ => hc.unique hβ he,?_⟩⟩
  rintro rfl
  exact he

theorem matchingBeta_energy {N : ℕ} {P : Mat N} (h : Regular P c) (hn : 0 < N)
    (hJ : 0 < J) (hj : Jz < J) (h₀ : p ≠ 0) (h₁ : |p| ≤ 1) :
    gibbs (xxz 0 J Jz P) (xxz 0 J Jz P) (matchingBeta P J Jz p) =
      mean (Mixed.state N p 0) (xxz 0 J Jz P) :=
  (((matchingBeta_spec h hn hJ hj h₀ h₁).2 _).mpr rfl).2

theorem Diffuse.matching_limit (g : Diffuse P c) (hp : 0 < p) (hp' : p < 1)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hr : Tendsto (fun k => |r k|) atTop (𝓝 p)) :
    Tendsto (fun k => matchingBeta (P k) J Jz (r k)) atTop (𝓝 (inverseTemp J p)) := by
  apply g.approximate_temperature hp hp' hz hj hr
  apply tendsto_const_nhds.congr'
  filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0),
    hr.eventually_const_lt hp,hr.eventually_lt_const hp'] with k hk hn h0 h1
  rw [matchingBeta_energy hk hn (hz.trans_lt hj) hj (abs_pos.mp h0) h1.le,sub_self,zero_div]

theorem Diffuse.pure_limit (g : Diffuse P c) (hz : 0 ≤ Jz) (hj : Jz < J) :
    Tendsto (fun k => matchingBeta (P k) J Jz 1) atTop atTop := by
  apply g.vanishing_temperature hz hj (r:=fun _ => 1)
    (by simp only [abs_one]; exact tendsto_const_nhds)
  apply tendsto_const_nhds.congr'
  filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0)] with k hk hn
  rw [matchingBeta_energy hk hn (hz.trans_lt hj) hj one_ne_zero (by simp),sub_self,zero_div]

end Squeezing.GraphEnergy.MeanField
