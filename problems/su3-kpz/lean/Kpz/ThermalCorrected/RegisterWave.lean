import Kpz.ThermalCorrected.PatternResponse
import Kpz.ThermalCorrected.CurrentAverage

/-!
# The spin transported by one register

A register of size `s` that moves through a chain of any length transports a wave of spins whose thermal size on `N` cuts is at most `C s² √N`. The register is so small compared
with the distance to the ends that the correction of the thermal state by the end interaction is negligible.
-/

noncomputable section

open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window Kpz.ThermalCorrected
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalTransport.Weighted (symPair)
open Kpz.ThermalState.Block FiniteRow.Renewal
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The thermal size in terms of the symmetric pairing. -/
theorem thermal_symPair {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (β : ℝ) (X : Matrix ι ι ℂ) :
    thermalNorm H β X^2 ≤ 2*(symPair H β X X).re := by
  have h₁ := thermalNorm_sq H β X hH
  have h₂ := thermalNorm_sq H β Xᴴ hH
  rw [conjTranspose_conjTranspose] at h₂
  have h₃ : 2*(symPair H β X X).re = (gibbs H β (Xᴴ*X)).re+(gibbs H β (X*Xᴴ)).re := by
    rw [symPair,← Complex.add_re]
    have : (2:ℝ) = ((2:ℂ)).re := by simp
    simp [Complex.add_re]
    ring
  rw [h₃,← h₁,← h₂]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {d m r : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {β κ : ℝ} {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ} {f : Completion S}

/-- The wave of the spins that a register transports through a chain. -/
theorem register_wave (hη : Isotropic η S) (M : ℝ) (h : (P.tagged κ).Passes r) (hw : ∀ c, (P.tagged κ).width c ≤ r) (β : ℝ)
    (hχ : 0 < Kpz.ThermalState.susceptibility η (S 2) β) {e L p : ℕ} (hp : 2 ≤ p) (hr : 2*p*r+1 ≤ e) (hL : 2*e+1 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u ≤ δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℝ}, ∀ᶠ s : ℕ in atTop, ∀ (hR : Ready L ((P.tagged κ).size L) b p s) (hx' : |u| ≤ 1/2), |u| ≤ b/2 →
      ∀ {n N a : ℕ}, 2*s ≤ a → a+N+s ≤ n+1 → N ≤ 2^s → ∀ k : ℝ,
        ∀ {Y : Joint (SymIdx 2 s) d (n+1)}, EndTerm (e+1) Y M →
        (∀ a : Fin 3, Commute Y (auxHom _ _ (Symmetric.spin s a) +
          siteHom (SymIdx 2 s) _ (∑ j : Fin (n+1), loc j (S a)))) →
        thermalNorm (Auxiliary.free η (SymIdx 2 s) n+Y) β
          (plane k N fun y => spinCut (h.steps hw hR hx' e (n+1)) S e (a+y)) ≤ C*((s:ℝ)^2*Real.sqrt N) := by
  obtain ⟨Θ⟩ := scale_exists η β
  obtain ⟨R⟩ := Cluster.rates (law η β Θ) e
  have hzero : MarkLimits (P.tagged κ) η β 0 0 := by
    have hz (X : ∀ n, Obs d n) : pairValue η β 0 X = fun _ => 0 := by
      funext j
      simp only [pairValue,map_zero,zero_mul,gibbs_zero_matrix]
    exact ⟨conjTranspose_zero, by rw [hz]; exact tendsto_const_nhds,
      by rw [hz, Complex.ofReal_zero]; exact tendsto_const_nhds⟩
  obtain ⟨hθ,C₀,G,δ,hC₀,hG₀,hδ,hseries⟩ := series_of_limits hη hzero h hw hχ Θ hp hr (Nat.zero_le e) hL R
  refine ⟨δ,hδ,fun u hu hu' => ?_⟩
  obtain ⟨D₀,hseries⟩ := hseries u hu hu'
  obtain ⟨J,hJ⟩ : ∃ J, J = Family.joinCost L p e ((P.tagged κ).size L) := ⟨_,rfl⟩
  have hJ₀ : 0 ≤ J := hJ ▸ Family.joinCost_nonneg ..
  obtain ⟨θ,hθe⟩ : ∃ θ, θ = Cluster.pressure (law η β Θ) η (S 2) β e := ⟨_,rfl⟩
  rw [← hθe] at hθ hseries
  obtain ⟨D,hD⟩ : ∃ D, D = sizeCost R e (probeCost J ‖S 2‖ e) ‖S 2‖ (1/(θ*u^2)) (EndTerm.weightCost Θ e M) (2*endPrice η (-β) e M) := ⟨_,rfl⟩
  have hv : 0 < 1/(θ*u^2) := by positivity
  refine ⟨Real.sqrt (2*|D|),Real.sqrt_nonneg _,fun {b} => ?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have htotal : ∀ᶠ j : ℕ in atTop, (law η β Θ).c/2 ≤ (law η β Θ).u j := by
    have hz : Tendsto (fun j : ℕ => (law η β Θ).K*(law η β Θ).ρ^j) atTop (𝓝 ((law η β Θ).K*0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (law η β Θ).rate.le (law η β Θ).small).const_mul _
    rw [mul_zero] at hz
    filter_upwards [hz.eventually (ge_mem_nhds (half_pos (law η β Θ).cpos))] with j hj
    have h' := (abs_le.mp (((law η β Θ).error j).trans hj)).1
    linarith
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp htotal
  -- the error of the state is smaller than any power times the number of cuts
  have herror : ∀ᶠ s : ℕ in atTop, (2:ℝ)^s*EndTerm.stateError Θ e M s*(s:ℝ)^2 ≤ 1 := by
    obtain ⟨A,hA⟩ : ∃ A, A = ((law η β Θ).c+(law η β Θ).K)*endPrice η (-β) e M*EndTerm.weightCost Θ e M*2^(e+1) := ⟨_,rfl⟩
    have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul A
    rw [mul_zero] at h₁
    filter_upwards [h₁.eventually (ge_mem_nhds one_pos),eventually_ge_atTop (e+1)] with s hs hs'
    refine le_trans (le_of_eq ?_) hs
    have h₂ : (2:ℝ)^s*(1/2)^(2*s-1-e) = 2^(e+1)*(1/2)^s := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hs'
      have e₁ : 2*(e+1+j)-1-e = (e+1+j)+j := by omega
      rw [e₁,pow_add (1/2:ℝ) (e+1+j) j,← mul_assoc,← mul_pow]
      rw [pow_add (1/2:ℝ) (e+1) j,← mul_assoc,← mul_pow]
      norm_num
    calc
      _ = ((law η β Θ).c+(law η β Θ).K)*endPrice η (-β) e M*EndTerm.weightCost Θ e M*((2:ℝ)^s*(1/2)^(2*s-1-e))*(s:ℝ)^2 := by rw [EndTerm.stateError]; ring
      _ = _ := by rw [h₂,hA]; ring
  filter_upwards [scales_eventually R e e,error_eventually Θ e M,herror,eventually_ge_atTop j₀,
    ht.eventually (eventually_ge_atTop (2*Family.joinCost L p e ((P.tagged κ).size L)/R.q)),
    ht.eventually (eventually_ge_atTop (4*Family.variationCost L ((P.tagged κ).size L))),hseries D₀ le_rfl (b:=b)]
    with s hSc hκ hκ' hsj hj hvar hX hR hx' hx n N a ha hn hN k Y hY hYspin
  have hw' := hSc.wide
  have hs₀ := hSc.pos
  have hs₄ := hSc.low
  have H := h.sweeps hw hR e hx' hx hs₄ (by omega) (by omega) (by omega) hL
  rw [← hJ] at H
  have hq : 2*(J/s) ≤ R.q := by
    rw [div_le_iff₀ R.pos,← hJ] at hj
    rw [← mul_div_assoc,div_le_iff₀ hs₀]
    linarith
  obtain ⟨X,-,hf,hf',-,-⟩ := hX hR hx' hx
  have hY' : (Auxiliary.free η (SymIdx 2 s) n+Y)ᴴ = Auxiliary.free η (SymIdx 2 s) n+Y := by rw [conjTranspose_add,free_herm,hY.herm]
  have E := hY.state (Θ:=Θ) (S:=S) (fun i => by
      have he := (P.tagged κ).near_spin (n:=n) hη.conserves (show 2*s-1 ≤ n by omega) i
      rwa [show 2*s-1+1 = 2*s by omega] at he)
    hYspin (by omega) (by omega) (hj₀ _ (by omega)) hκ
  have hNκ : N*EndTerm.stateError Θ e M s*(s:ℝ)^2 ≤ 1 := by
    refine le_trans ?_ hκ'
    have : (N:ℝ) ≤ 2^s := by exact_mod_cast hN
    have := E.positive
    gcongr
  have h₁ := H.wave_size (Θ:=Θ) (n:=n+1) hJ₀ hη R hSc hq (by omega) E ha hn hNκ hv hf hf' k
  rw [← hD] at h₁
  have h₂ := (thermal_symPair hY' β _).trans (mul_le_mul_of_nonneg_left h₁ zero_le_two)
  refine le_trans (Real.le_sqrt_of_sq_le h₂) ?_
  have h₃ : Real.sqrt (2*|D|)*((s:ℝ)^2*Real.sqrt N) = Real.sqrt ((2*|D|)*((s:ℝ)^4*N)) := by
    rw [Real.sqrt_mul (x:=2*|D|) (by positivity) ((s:ℝ)^4*N),Real.sqrt_mul (x:=(s:ℝ)^4) (by positivity) N,show (s:ℝ)^4 = ((s:ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [h₃]
  refine Real.sqrt_le_sqrt ?_
  have h₄ : D*((s:ℝ)^4*N) ≤ |D| *((s:ℝ)^4*N) := mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
  calc _ = 2*(D*((s:ℝ)^4*N)) := by ring
    _ ≤ 2*(|D| *((s:ℝ)^4*N)) := by linarith
    _ = _ := by ring

end Kpz.ThermalTransport.FiniteRow.SpinMoment
