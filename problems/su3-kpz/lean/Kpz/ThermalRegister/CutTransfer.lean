import Kpz.ThermalRegister.CutScales
import Kpz.ThermalCells.Scattering

/-!
# Stability of the recurrent lower bound under grouping

Unpacking a cell introduces a frequency-squared error. On the whole
candidate range this error is uniformly smaller than the lower bound
once the register is large.
-/

noncomputable section

open Finset Filter Matrix Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.Yangian Kpz.ThermalCurrent Kpz.ThermalTransport
open scoped InnerProductSpace Kronecker

theorem Kpz.ThermalCurrent.RecurrentMass.compare {X Y : ℝ → ℝ → ℝ} {a b C ε : ℝ}
    (h : RecurrentMass X) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ C) (hε : 0 < ε) (e : ∀ k w, |k| ≤ ε → X (b*k) w ≤ a*Y k w + C*w^2) :
    RecurrentMass Y := by
  obtain ⟨M,K,r,hM,hK,hr,h⟩ := h
  refine ⟨M/(2*a),K,min ε (r/b),by positivity,hK,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*C*K/M))] with s hs hs₁ hs₂ hs₃
  intro k hk
  have hs₁' : 1 ≤ (s:ℝ) := by exact_mod_cast hs₁
  have hs' : 0 < (s:ℝ) := zero_lt_one.trans_le hs₁'
  obtain ⟨he,hb'⟩ := lt_min_iff.mp hk
  have hk' := (le_mul_of_one_le_right (abs_nonneg k) (one_le_pow₀ hs₁')).trans he.le
  have hr' : |b*k| * (s:ℝ)^2 < r := by
    rw [abs_mul,abs_of_pos hb,mul_assoc,mul_comm]
    exact (lt_div_iff₀ hb).mp hb'
  obtain ⟨t,ht,hu,hm⟩ := hs _ hr'
  refine ⟨t,ht,hu,?_⟩
  have ht' : 0 < t := (inv_pos.mpr hs').trans_le ht
  have ht₃ : t^3 ≤ 1 := hu.trans (div_le_one_of_le₀ hs₂ hs'.le)
  have ht₁ : t ≤ 1 := le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
    (by norm_num : (0:ℝ) ≤ 1) (by simpa using ht₃)
  have hq : t^4 ≤ K/s := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) ht₁).trans hu
  have hp : 8*C*t^4 ≤ M := calc
    _ ≤ 8*C*(K/s) := by gcongr
    _ ≤ M := by
      rw [← mul_div_assoc,div_le_iff₀ hs',mul_comm M]
      exact (div_le_iff₀ hM).mp hs₃
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*a)]
  linarith only [hm.trans (e _ _ hk'),mul_le_mul_of_nonneg_right hp (sq_nonneg t)]

namespace Kpz.ThermalTransport

namespace Equilibrium.Balance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H} {m : ℕ} [NeZero m]

theorem recurrent_transfer (B : E.Balance m) (A : Charge E) (ha : A.q = ∑ i, B.q i)
    (hp : 0 < (E.phi (∑ i, B.q i) (∑ i, B.q i) 0 0).re)
    (h : RecurrentMass A.spectrum.currentMass) :
    RecurrentMass (B.charge hp).spectrum.currentMass := by
  obtain ⟨C,hc,hC⟩ := B.current_comparison A ha hp
  obtain ⟨ε,hε,hnear⟩ := phaseSum_near m
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine h.compare (a:=8) (by norm_num) hm (show 0 ≤ 4*C by positivity) hε ?_
  intro k w hk
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (hnear k hk) 2)
    (A.spectrum.currentMass_nonneg (m*k) w)
  linarith [(hC k w).2]

end Equilibrium.Balance

namespace GibbsLimit

theorem component_recurrent {d m : ℕ} [NeZero d] [NeZero m] {η : Bond d} {h : Two d}
    {β : ℝ} (G : GibbsLimit η β) (he : η.h = toCfg h) (q : Fin m → One d)
    (hi : Commute h (total (∑ i, q i)))
    (hp : 0 < (G.equilibrium.phi (G.probe ((∑ i, q i) ⊗ₖ 1))
      (G.probe ((∑ i, q i) ⊗ₖ 1)) 0 0).re)
    {L : ℂ} (hr : G.PhysicalResponses (∑ i, q i) L) (hl : L ≠ 0) :
    RecurrentMass (G.componentCharge he q hi hp).spectrum.currentMass := by
  let hc := sum_conservation he q hi
  let hq := G.sum_positive q hp
  let A := G.charge (∑ i, q i) hc hq
  have ha : A.q = ∑ i, (G.components he q hi).q i := by
    rw [G.sum_components,G.probe_left]; rfl
  exact (G.components he q hi).recurrent_transfer A ha (by rw [G.sum_components]; exact hp)
    (((hr.responses hc hq).overlap hl).scales A.weak)

end GibbsLimit
end Kpz.ThermalTransport
