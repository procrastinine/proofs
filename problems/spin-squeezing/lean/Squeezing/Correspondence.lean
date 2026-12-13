module

public import Squeezing.QuadraticLimit

@[expose] public section

/-!
# Easy-plane order and the clock for scalable spin squeezing

The clock theorem separates two issues. A rotationally invariant energy
can select a macroscopic total spin in equilibrium. The curvature in the
conserved charge determines whether the fully polarized quench has enough
time to squeeze. The two tests meet at an observation time linear in the
volume. The statement is about a prepared state, so coincidence of the
preparation energy and the Gibbs energy is a further condition to verify
when a temperature is assigned by the quench.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture GuardHilbert Filter
open scoped Topology

/-- Arbitrarily small ordinary Wineland cost within a specified time
window, for all sufficiently large sizes. -/
def gainWithin (f : Family) (T : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ∃ t ∈ Set.Icc 0 (T k), squeezeWitness
      (Protection.schrodinger (f.H k) t (plusX (f.sites k))) ε

/-- The stronger property also retains nearly full polarization from
time zero up to the chosen readout. -/
def polarizedGainWithin (f : Family) (T : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    let ψ s := Protection.schrodinger (f.H k) s (plusX (f.sites k))
    ∃ t ∈ Set.Icc 0 (T k), squeezeWitness (ψ t) ε ∧
      ∀ s ∈ Set.Icc 0 t, (f.sites k : ℝ)^2/4 * (1-ε) ≤
        (expval (jx (f.sites k)) (ψ s))^2

theorem polarizedGainWithin.gain {f : Family} {T : ℕ → ℝ}
    (h : polarizedGainWithin f T) : gainWithin f T := by
  intro ε he
  filter_upwards [h ε he] with k hk
  obtain ⟨t,ht,hw,_⟩ := hk
  exact ⟨t,ht,hw⟩

namespace Quadratic
variable {f : Family} {T : ℕ → ℝ} {β : ℝ}

theorem speed_necessary (d : Quadratic f) (h : gainWithin f T) :
    Tendsto (fun k => d.a k * f.sites k * T k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let B := max b 1
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := 1/(2*(1+(1+B)^2))
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [h ε he,f.growing.eventually (eventually_gt_atTop 0)] with k hk hn
  obtain ⟨t,⟨ht,ht'⟩,hw⟩ := hk
  rw [d.hamiltonian] at hw
  have hs := speed_limit (d.invariant k) hn (d.nonneg k) ht hw
  by_contra! hc
  have hN : 0 ≤ d.a k * f.sites k := mul_nonneg (d.nonneg k) (Nat.cast_nonneg _)
  have hg : d.a k * f.sites k * t ≤ B :=
    (mul_le_mul_of_nonneg_left ht' hN).trans (hc.le.trans (le_max_left b 1))
  have hh := pow_le_pow_left₀ (show 0 ≤ 1+d.a k*f.sites k*t by
    exact add_nonneg zero_le_one (mul_nonneg hN ht)) (add_le_add_right hg 1) 2
  have hv : ε*(1+(1+B)^2) = 1/2 := by unfold ε; field_simp
  linarith only [hs,hv,mul_le_mul_of_nonneg_left hh he.le]

theorem speed_sufficient (d : Quadratic f) (hT : ∀ᶠ k in atTop, 0 ≤ T k)
    (h : Tendsto (fun k => d.a k * f.sites k * T k) atTop atTop) :
    polarizedGainWithin f T := by
  intro ε he
  let G := Real.sqrt (3/ε)
  have hg : 0 < G := by unfold G; positivity
  have hq : 3/G^2 = ε := by
    unfold G
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hn : Tendsto (fun k => (f.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp f.growing
  have hr : Tendsto (fun k => (f.sites k:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp hn
  filter_upwards [hT,f.growing.eventually (eventually_ge_atTop 64),
    hn.eventually (eventually_ge_atTop (G^3)),h.eventually (eventually_ge_atTop (Real.pi/2*G)),
    hr.eventually (eventually_ge_atTop (1/ε))] with k ht h64 hG hclock hsize
  obtain ⟨t,h0,h1,hc,hw⟩ := clock_upper (d.invariant k) h64 ht hg hG hclock
  rw [hq] at hw
  rw [d.hamiltonian]
  refine ⟨t,⟨h0,h1⟩,hw,?_⟩
  intro s hs
  apply le_trans _ (hc s hs.1 hs.2)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpos := lt_of_lt_of_le (by positivity : (0:ℝ)<1/ε) hsize
  apply sub_le_sub_left
  exact (div_le_iff₀ hpos).2 (by linarith only [(div_le_iff₀ he).1 hsize])

/-- Necessary and sufficient clock condition at arbitrary observation
windows. The necessary half does not assume a lower contrast bound. -/
theorem gain_iff (d : Quadratic f) (hT : ∀ᶠ k in atTop, 0 ≤ T k) :
    gainWithin f T ↔ Tendsto (fun k => d.a k * f.sites k * T k) atTop atTop :=
  ⟨d.speed_necessary, fun h => (d.speed_sufficient hT h).gain⟩

theorem polarized_iff (d : Quadratic f) (hT : ∀ᶠ k in atTop, 0 ≤ T k) :
    polarizedGainWithin f T ↔ Tendsto (fun k => d.a k * f.sites k * T k) atTop atTop :=
  ⟨fun h => d.speed_necessary h.gain, d.speed_sufficient hT⟩

/-- Easy-plane order is exactly total-spin order together with
uninterrupted squeezing by a time at most N. -/
theorem correspondence (d : Quadratic f) (hβ : 0 < β) :
    ordered f β ↔ macroscopic f β ∧ gainWithin f (fun k => f.sites k) := by
  rw [d.order_iff hβ,d.gain_iff (Eventually.of_forall fun k => Nat.cast_nonneg _)]
  simp only [sq,mul_assoc]

/-- One can demand near-full polarization at every earlier time in
the same equivalence. -/
theorem polarized_correspondence (d : Quadratic f) (hβ : 0 < β) :
    ordered f β ↔ macroscopic f β ∧ polarizedGainWithin f (fun k => f.sites k) := by
  rw [d.order_iff hβ,d.polarized_iff (Eventually.of_forall fun k => Nat.cast_nonneg _)]
  simp only [sq,mul_assoc]

end Quadratic
end Squeezing
