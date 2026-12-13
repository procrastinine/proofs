module

public import Squeezing.GraphEnergyRadialOrderedWindow

@[expose] public section

/-!
# Sources with separate angular and axial entropy costs
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open Gaussian (step step_pos)
variable {C K τ W R : ℝ}

open Gaussian (step_normal step_sq step_le)
open DiffuseSpin (stability phase_size tiltCost tiltCost_pos)
variable {a b e w r z q s κ ξ D : ℝ}

theorem perturbed_size (h : Regular P 0) (hn : 0 < N) (ha : 0 ≤ a) (hu : a ≤ u)
    (ht : |t| ≤ width u c) :
    SizeBound (perturb P a t) (sizeFactor u * (1+frob P)) := by
  have hh : |a+t| ≤ u+1 :=
    (abs_add_le a t).trans (add_le_add ((abs_of_nonneg ha).le.trans hu) (ht.trans (width_le _ _)))
  rw [perturb,←add_smul]
  refine (((regular_size h hn).1.scaled (a+t)).mono (mul_le_mul_of_nonneg_right
    ?_ (add_nonneg zero_le_one (frob_nonneg P))))
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  unfold sizeFactor
  linarith only [hh,hs,sq_nonneg (u-1/2)]

theorem perturbed_stiff (h : Regular P 0) (hg : Gap P c) (hn : 0 < N)
    (ha : 0 ≤ a) (hu : a+κ ≤ u) (hk : 0 < κ) (ht : |t| ≤ width u c) :
    Stiff (a • uniform N + perturb P a t + κ • uniform N) u (6*width u c) := by
  have hh := ((regular_centered h hn).scale t).stiff hn
  have he := ((stiff_scaled hg hn ha (show a ≤ u-κ by linarith only [hu])).add hh).add
    (flat_stiff N κ)
  rw [add_zero,sub_add_cancel] at he
  rw [perturb_eq]
  apply he.weaken hn
  have hp : width u c ≤ u*min c 1/16 := min_le_right _ _
  linarith only [ht,hp,abs_nonneg t,mul_le_mul_of_nonneg_left (min_le_right c 1) hk.le]

theorem centered_directional (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (ha : 0 ≤ a) (hv : 0 ≤ v) (hx : a+κ ≤ u) (hy : v+τ ≤ u)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hq : Support w u q)
    (hr : |r| ≤ width u c) (hs : |s| ≤ width u c) (ht : |t| ≤ width u c) :
    Capped (coupling P a v + V (r • (P-uniform N)) (s • (P-uniform N)) (t • (P-uniform N)))
      (N*q + multiplier u (width u c)*(1+frob P) - Real.log κ - Real.log τ/2) := by
  have ha' : a ≤ u := by linarith only [hk,hx]
  have hv' : v ≤ u := by linarith only [hτ,hy]
  have h₀ : |(0:ℝ)| ≤ width u c := by rw [abs_zero]; exact (width_pos hu hc).le
  obtain ⟨hw,_,hp,hm⟩ := mixed_profile h hn hu h₀
  have hh := four_directional hn (Or.inl rfl : X = X ∨ X = Y) hq
    (perturb_centered h hn ha ha' hr) (perturb_centered h hn ha ha' hs)
    (perturb_centered h hn hv hv' ht) hw
    (by unfold rowBound; linarith only [hu])
    (by rw [abs_of_nonneg ha,abs_of_nonneg hv,rowBound]; linarith only [ha',hv'])
    (perturbed_stiff h hg hn ha hx hk hr) (perturbed_stiff h hg hn ha hx hk hs)
    (perturbed_stiff h hg hn hv hy hτ ht) (by positivity) hp hm
    (width_pos hu hc) (width_le _ _) hk hk' hτ hτ' (by linarith)
  rw [perturb_eq,perturb_eq,perturb_eq,V_add,cross_scale,
    Complex.ofReal_zero,zero_scale_op,add_zero] at hh
  have hR := directional_remainder hu (le_add_of_nonneg_right (frob_nonneg _))
    (perturbed_size h hn ha ha' hr) (perturbed_size h hn ha ha' hs)
    (perturbed_size h hn hv hv' ht) (discounted_mixed h hn hu h₀ le_rfl) (width u c)
  intro σ d
  change _ + mean σ (V _ _ _ + _) ≤ _
  linarith only [hh σ d,hR]


namespace OrderedWindow
variable (h : OrderedWindow P u v m c τ K t)
include h

theorem centered (hr : |r| ≤ width 2 c) (hs : |s| ≤ width 2 c) (hz : |z| ≤ width 2 c) :
    Capped (coupling P u v + V (r • (P-uniform N)) (s • (P-uniform N)) (z • (P-uniform N)))
      (N*pressure u m + Real.log (Real.sqrt N) + orderedPrice K c τ t) := by
  have h₀ : |(0:ℝ)| ≤ step N := by rw [abs_zero]; exact (step_pos h.size).le
  obtain ⟨w,q,hq,hp⟩ := h.pressure_adjust h₀
  have hu := (h.room h₀).1
  have hw := critical_width h.stiffness hu
  have hy : v+τ ≤ u+0+step N/t := by linarith only [h.axial,h.margin,hu]
  have hh := centered_directional h.regular h.gap h.size h.stiffness
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hu) h.phase.positive.le h.nonneg
    (by rw [add_zero]) hy h.slack.1 (h.slack.2.trans (step_le h.size)) h.margin
    h.margin_le hq (hr.trans hw) (hs.trans hw) (hz.trans hw)
  rw [mul_zero,zero_mul,add_zero (_ + orderedPrice K c τ t)] at hp
  exact fun σ d => (hh σ d).trans hp

theorem sources (hξ : |ξ| ≤ step N) (hb : 0 ≤ b) (he : 0 ≤ e) (hy : b+e+τ ≤ 2)
    (hA : A = X ∨ A = Y) (hr : |r| ≤ width 2 c) (hz : |z| ≤ width 2 c) :
    Capped (coupling P (u+ξ) b + (e:ℂ) • component Z (uniform N) +
      (r:ℂ) • Sharp.fields P + (z:ℂ) • Sharp.cross A Z (P-uniform N))
      (N*pressure u m + Real.log (Real.sqrt N) + orderedPrice K c τ t + N*ξ*m^2) := by
  obtain ⟨w,q,hq,hp⟩ := h.pressure_adjust hξ
  have hu := (h.room hξ).1
  have hw := critical_width h.stiffness hu
  have ha : 0 ≤ u+ξ := by linarith only [(abs_le.mp hξ).1,h.super,step_le h.size]
  have hh := axial_cap h.regular h.gap h.size h.stiffness
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hu) ha hb (s:=0) (by rw [add_zero])
    (by rw [add_zero]; exact hy.trans hu) le_rfl he h.slack.1
    (h.slack.2.trans (step_le h.size)) h.margin h.margin_le hq hA (hr.trans hw) (hz.trans hw)
  rw [Complex.ofReal_zero,zero_scale_op,add_zero,z_halfSpin,←component_uniform] at hh
  exact fun σ d => (hh σ d).trans hp

theorem equilibrium_sources (he : 0 ≤ e) (he' : e ≤ τ) (hA : A = X ∨ A = Y)
    (hr : |r| ≤ width 2 c) (hz : |z| ≤ width 2 c) :
    Capped (coupling P u v + (e:ℂ) • component Z (uniform N) +
      (r:ℂ) • Sharp.fields P + (z:ℂ) • Sharp.cross A Z (P-uniform N))
      (N*pressure u m + Real.log (Real.sqrt N) + orderedPrice K c τ t) := by
  have hh := h.sources (ξ:=0) (by rw [abs_zero]; exact (step_pos h.size).le)
    h.nonneg he (by linarith only [he',h.axial]) hA hr hz
  rwa [add_zero,mul_zero,zero_mul,add_zero] at hh

theorem tilted (hξ : |ξ| ≤ step N) :
    Capped (coupling P (u+ξ) ((1+ξ/u)*v))
      (N*pressure u m + Real.log (Real.sqrt N) + orderedPrice K c τ t + N*ξ*m^2) := by
  have hu := h.phase.positive
  have hv := h.nonneg
  have ha : |ξ/u| ≤ 1 := by
    rw [abs_div,abs_of_pos hu,div_le_iff₀ hu,one_mul]
    linarith only [hξ,step_le h.size,h.super]
  have h₁ : 0 ≤ (1+ξ/u)*v := mul_nonneg (by linarith only [(abs_le.mp ha).1]) hv
  have h₂ : (1+ξ/u)*v + 0 + τ ≤ 2 := by
    have hi : (ξ/u)*v ≤ step N := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hu]
      exact (mul_le_mul_of_nonneg_right ((le_abs_self ξ).trans hξ) hv).trans
        (mul_le_mul_of_nonneg_left h.easy.le (step_pos h.size).le)
    linarith only [hi,h.small,h.axial]
  have h₀ : |(0:ℝ)| ≤ width 2 c := by
    rw [abs_zero]; exact (width_pos (by norm_num) h.stiffness).le
  have hh := h.sources hξ h₁ le_rfl h₂ (Or.inl rfl : X = X ∨ X = Y) h₀ h₀
  simpa only [Complex.ofReal_zero,zero_scale_op,add_zero] using hh


end OrderedWindow

end Squeezing.GraphEnergy.Radial
