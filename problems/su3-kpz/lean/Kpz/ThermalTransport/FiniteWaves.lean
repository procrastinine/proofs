import Kpz.ThermalTransport.CutTotals
import Kpz.ThermalTransport.WavePowers

/-!
# Sufficient finite-wave data for a spectral upper bound

The mixing input concerns a single polynomial wave length per scale.
A different row family may be used for each desired exponent. It need
not be unitary or have a scalar action on any prescribed subspace.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β)

open WaveScales PhysicalCut

/-- The power saved by the row product at one wave length. -/
def FiniteWaves (q : One d) (z : G.form.H) (a M : ℕ) : Prop :=
  ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ R : ℕ → G.PhysicalCut q,
    (∀ s : ℕ, 1 ≤ s → ∀ k W, ‖G.equilibrium.packet k W (R s).b‖ ≤ C*(s:ℝ)^2) ∧
    ∀ᶠ r : ℕ in atTop, ∀ k : ℝ,
    let W := r^(duration a M+1)
    ‖G.equilibrium.wave (prodOp (operator R) (rows a M r) z) k W‖ ≤
      D * Real.sqrt W / (r:ℝ)^gain a M

variable {G} {q : One d} {y z : G.form.H} {a M : ℕ} {A : ℝ}

/-- The power of the time integral equals the cost power. -/
theorem FiniteWaves.integrated (h : G.FiniteWaves q z a M)
    (hp : 0 < G.susceptibility q)
    (hy : Singlet.IsGen G.form.U y (z-G.form.embed (spinCurrent η q)))
    (hA : 0 ≤ A) (hb : ∀ k W, ‖G.equilibrium.packet k W y‖ ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ r : ℕ in atTop, ∀ k : ℝ,
      ‖G.equilibrium.packet k (r^(duration a M+1))
        (timeSum G.form.U ((r:ℝ)^duration a M) (G.form.embed (spinCurrent η q)))‖ ≤
          D * (r:ℝ)^chargePower a M := by
  obtain ⟨C,D,hC,hD,R,hb',hr⟩ := h
  let c := Real.sqrt (G.susceptibility q) * C
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨D + 2 * (c*M) + 2*A,by positivity,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with r hm h₁ k
  let W := r^(duration a M+1)
  have hw : 1 ≤ W := one_le_pow₀ h₁
  have hu : 1 ≤ (r:ℝ)^chargePower a M := one_le_pow₀ (by exact_mod_cast h₁)
  have h₀ := hm k
  dsimp only at h₀
  rw [mul_div_right_comm] at h₀
  have hh := wave_integrated R hp (fun s hs => hb' s hs k W)
    (valid a M h₁) (show 0 ≤ (r:ℝ)^duration a M by positivity) hy (hb k W) hw h₀
  rw [balance a M h₁] at hh
  refine hh.trans ?_
  have hl := mul_le_mul_of_nonneg_left (price_real a M h₁) hc
  change _ + 2 * (c * _) + 2 * A ≤ _
  linarith [mul_le_mul_of_nonneg_left hu hA]

theorem FiniteWaves.bounds (h : G.FiniteWaves q z a M)
    (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (hy : Singlet.IsGen G.form.U y (z-G.form.embed (spinCurrent η q)))
    (hA : 0 ≤ A) (hb : ∀ k W, ‖G.equilibrium.packet k W y‖ ≤ A)
    {C ρ : ℝ} {b : ℕ} (hC : 1 ≤ C) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hl : ∀ {T : ℝ} {W : ℕ}, 1 ≤ T → C*T ≤ W →
      G.ApproximableFrom W b (T*C) ρ (timeSum G.form.U T (G.form.embed (spinCurrent η q)))) :
    Bounds (G.charge q hc hp).spectrum.currentMass (duration a M) (2*gain a M) := by
  obtain ⟨D,hD,hu⟩ := h.integrated hp hy hA hb
  have hC' := zero_le_one.trans hC
  refine ⟨_,G.probeCost_pos hp b hD hC' hρ,?_⟩
  filter_upwards [hu,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop C)]
    with r hh hr h₁ k w hw ht
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hT : 1 ≤ (r:ℝ)^duration a M := one_le_pow₀ hr'
  have hW : C * (r:ℝ)^duration a M ≤ ((r^(duration a M+1):ℕ):ℝ) := by
    rw [Nat.cast_pow,pow_succ',mul_comm C,mul_comm (r:ℝ)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  rw [← scale_ratio a M hr]
  exact G.probe_current hc hp (one_le_pow₀ hr') hT
    ((le_mul_of_one_le_left (zero_le_one.trans hT) hC).trans hW) hw.le ht
    hC' hρ hρ' (hl hT hW) (hh k)

end Kpz.ThermalTransport.GibbsLimit
