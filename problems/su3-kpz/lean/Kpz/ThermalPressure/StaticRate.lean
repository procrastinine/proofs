import Kpz.ThermalPressure.KernelRecoverRate
import Kpz.ThermalPressure.KernelStatic

/-!
# The rate of the resolution of the static frequency

The resolution of a frequency depends on the rows only through a window for their second
moments, a sine comparison with the fusion limit and the shape of the weights. Here these are
taken as hypotheses, with the dependence on the parameters that the physical rows provide, and
the parameters are chosen as powers of the scale `N`. The mean deviation of the static
frequency from its band approximation is then of order `M² σ²` up to logarithms, where `M` is
the scale of the cutoff and `σ` the size of the momenta.
-/

noncomputable section

open Finset Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open Kpz.ThermalHierarchy Kpz.ThermalState Kpz.ThermalState.Fusion
open scoped Topology BigOperators ENNReal

namespace Kpz.ThermalPressure.Kernel

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {site : RowIndex d}
  {P W : Fusion.Family d} {J : ℂ}

omit [NeZero d] in
set_option maxHeartbeats 1000000 in
open SineSymbol Riemann Joint HalfLine in
/-- The rate of the resolution of the static frequency, for a measure `μ` of mass at most one with
a window over an arc of half width `h` and a sine comparison with explicit error. -/
theorem static_rate (hk : KernelIdentity site P W unitFlow 0)
    (hw : WeightLaw P W 0 J) (C : Cutoff) {Cr δr Cs Rr G₁ Y Jw Z wm Cu : ℝ} {p pu : ℕ}
    (hδr : 0 < δr) (hCr : 0 ≤ Cr) (hCs : 0 ≤ Cs) (hRr : 0 ≤ Rr) (hG₁ : 0 ≤ G₁) (hY : 0 ≤ Y)
    (hJ : 1 ≤ Jw) (hZ : 0 ≤ Z) (hwm0 : 0 ≤ wm) (hCu : 0 ≤ Cu) (a L₀ : ℕ) :
    ∃ C₀ : ℝ, ∀ {μ₀ μ : Measure Ω} [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ]
      {G : RowIndex d → Ω → ℂ → ℂ} {SB : ℕ → ℝ → ℝ} {N h' hψ σ M : ℝ},
      μ.real Set.univ ≤ 1 → 2 ≤ N → 1 ≤ h' * N^a → h' ≤ hψ → hψ ≤ 1 → hψ ≤ σ → 2 ≤ M →
      Fusion.width site ≤ M → M ≤ N →
      (∀ (k : ℕ) (Wt : ℝ), 0 ≤ Wt → 0 ≤ SB k Wt ∧
        SB k Wt ≤ Cs*((3+k)*(3*M+1)) + (k+2)*Rr + G₁ + Real.log (1 + Wt)) →
      (∀ {T r L : ℝ}, 1/2 ≤ T → T < 1 → 1 ≤ r → 1 ≤ σ^2*r^2 → 1 ≤ hψ*σ^2*r^3 → 256*Jw*r ≤ L →
        Continuation.apertureCost Z p (3*M) T + 32*hψ*wm ≤ hψ*L →
        Continuation.apertureCost Z p (3*M) T + 32*hψ*wm ≤ hψ*σ^2*L →
        RowSum.Window μ G M r (Joint.rate hψ σ (HalfLine.budget (4*Jw) L)) T
          (Continuation.apertureCost Z p (3*M) T) ∧
        (2/L)*Continuation.apertureCost Z p (3*M) T ≤
          (Joint.rate hψ σ (HalfLine.budget (4*Jw) L))^2) →
      (∀ {Δ δ Tap : ℝ} {K L : ℕ}, 0 ≤ Δ → 0 < δ →
        (∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
          |δ⁻¹ * cell (bandDensity P W 0 C M) Δ K i k| ≤ 1) → 2*δ⁻¹ ≤ L → 1/2 < Tap → Tap < 1 →
        1 - Tap ≤ δr / (1 + SB (L + (rowSupport d M).card * (2*K))
          ((2*L+1)*h' * Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
            |cell (bandDensity P W 0 C M) Δ K i k|) * Y))^2 →
        RowSum.SineComparison μ G site unitFlow P W 0 C M Tap δ
          ((∑ i ∈ rowSupport d M, ∫ x, |RowSum.g W 0 i x * (1+|x|)|) *
            (2 * Real.sqrt (4 * bound μ₀ 0 1 (bandDensity P W 0 C M) M
                (Continuation.apertureCost Cu pu (3*M) (1/2)) Δ K 0 δ⁻¹ +
                2 * (8 / (Real.pi * h') * ((4:ℝ)/((L:ℝ)+1)))^2) +
              Cr * (2 + Real.sqrt (4 * bound μ₀ 0 1 (bandDensity P W 0 C M) M
                (Continuation.apertureCost Cu pu (3*M) (1/2)) Δ K 0 δ⁻¹ +
                2 * (8 / (Real.pi * h') * ((4:ℝ)/((L:ℝ)+1)))^2)) *
              (1 + SB (L + (rowSupport d M).card * (2*K))
                ((2*L+1)*h' * Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
                  |cell (bandDensity P W 0 C M) Δ K i k|) * Y))^2 * (1 - Tap)))) →
      Integrable (RowSum.deviation G site unitFlow P W 0 C M) μ ∧
      (∫ w, |RowSum.deviation G site unitFlow P W 0 C M w| ∂μ) ≤
        C₀ * hψ * (3*M*(σ^2 * (1 + ‖J‖ * M) * (1 + Real.log N)^14) + 1/N^L₀) := by
  obtain ⟨E₀,hE₀,hres⟩ := RowSum.resolution (Ω := Ω) hk hw
  obtain ⟨A₀,hA⟩ := RowSum.shape hw
  obtain ⟨U₀,hU₀,hband⟩ := hw.envelope C
  obtain ⟨K₀,hK₀⟩ := RowSum.mask_step C
  have hA₀ : 0 ≤ A₀ := hA.nonneg
  -- the constants
  obtain ⟨CS,hCS,hsum⟩ := sum_rate (Ck := 2 + 12*d) (Cr := 1) (CX := 12*d) (CZ := 5) hCs hRr
    le_rfl hG₁ hY (by positivity) zero_le_one (by positivity) (by norm_num) 11
  obtain ⟨Cη,hCη,heta⟩ := eta_bounds hδr hCS (11 + 12)
  obtain ⟨CW,hCW,haper⟩ := aperture_bounds hZ hCη p
  obtain ⟨Cb,hCb,hsine⟩ := sine_rate (d := d) (X₁ := 0) (X₂ := 0) (h₀ := 0) (CB := 1 + 8*Cu*12^pu)
    le_rfl le_rfl hU₀.le le_rfl (by positivity) pu 0
  have hJT := norm_nonneg J
  set e := pu + 3 + 4 + a + L₀ with he_def
  have he1 : (1:ℝ) ≤ e := by rw [he_def]; push_cast; linarith
  have hlJ : 0 ≤ Real.log (256*Jw + 32*wm + 1) := Real.log_nonneg (by linarith)
  have hCε : 0 ≤ (3*d*Real.pi*A₀*(1+3*‖J‖))*(2*Real.sqrt (4*Cb+242) +
      Cr*(2 + Real.sqrt (4*Cb+242))) := by positivity
  obtain ⟨C₀,hC₀⟩ := rate_scaled (d := d) (U₀ := U₀) (Jw := Jw) hE₀ hA₀ hK₀.1
    (mul_nonneg (abs_nonneg ((unitFlow : Flows) 0))
      (by positivity : (0:ℝ) ≤ Fusion.width site^4)) hJT (sq_nonneg Real.pi)
    (mul_nonneg hCη (by linarith : (0:ℝ) ≤ e))
    (mul_nonneg hCW (by linarith : (0:ℝ) ≤ e))
    (by positivity : (0:ℝ) ≤ Real.log (256*Jw + 32*wm + 1) + CW*e + 3*e)
    (by positivity : (0:ℝ) ≤ 2*(CW*e) + 6*e + 1) hCε (pu+3) a L₀
  refine ⟨C₀,?_⟩
  intro μ₀ μ _ _ G SB N h' hψ σ M hμ' hN hψN' hh'ψ hψ1 hσψ hM hwidth hMN hSB hwin hsin
  -- the scale `s = N^e` and the parameters
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hN0 : (0:ℝ) < N := by linarith
  have hh'0 : 0 < h' := by
    refine not_le.mp fun h0 => ?_
    have : h'*N^a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
    linarith
  have hψ0 : 0 < hψ := by linarith
  have hh'1 : h' ≤ 1 := by linarith
  have hψN : 1 ≤ hψ * N^a := hψN'.trans (by gcongr)
  have hM1 : (1:ℝ) ≤ M := by linarith
  obtain ⟨s,hs⟩ : ∃ s : ℝ, s = N^e := ⟨_,rfl⟩
  have hs1 : 1 ≤ s := hs ▸ one_le_pow₀ hN1
  have hs0 : 0 < s := by linarith
  have hNs : N ≤ s := by
    rw [hs]
    calc N = N^1 := (pow_one N).symm
      _ ≤ N^e := pow_le_pow_right₀ hN1 (by omega)
  have hs2' : 2 ≤ s := hN.trans hNs
  have hMs : M ≤ s := hMN.trans hNs
  have hNa : N^a ≤ s := by rw [hs]; exact pow_le_pow_right₀ hN1 (by omega)
  have h's : 1 ≤ h'*s := by
    have := mul_le_mul_of_nonneg_left hNa hh'0.le
    linarith
  have hψs : 1 ≤ hψ*s := h's.trans (by gcongr)
  have hlogs : 1 + Real.log s ≤ e*(1 + Real.log N) := by
    rw [hs, Real.log_pow]
    have := Real.log_nonneg hN1
    linarith
  have hls0 := Real.log_nonneg hs1
  obtain ⟨δ,hδ⟩ : ∃ δ : ℝ, δ = 1/s^2 := ⟨_,rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; exact one_le_pow₀ hs1
  have hτv : δ⁻¹*δ = 1 := inv_mul_cancel₀ hδ0.ne'
  have hδi : δ⁻¹ = s^2 := by rw [hδ, one_div, inv_inv]
  have hδs2 : δ*s^2 = 1 := by rw [hδ]; field_simp
  obtain ⟨Δ,hΔ⟩ : ∃ Δ : ℝ, Δ = δ^4/(1+U₀) := ⟨_,rfl⟩
  obtain ⟨K,hK⟩ : ∃ K : ℕ, K = ⌈(δ^5)⁻¹⌉₊ := ⟨_,rfl⟩
  obtain ⟨Lh,hLh⟩ : ∃ Lh : ℕ, Lh = ⌈(δ^2)⁻¹⌉₊ := ⟨_,rfl⟩
  have hδ5 : 0 < δ^5 := pow_pos hδ0 5
  have hK1 : 1 ≤ (K:ℝ)*δ^5 := by
    have : (δ^5)⁻¹ ≤ (K:ℝ) := hK ▸ Nat.le_ceil _
    calc (1:ℝ) = (δ^5)⁻¹*δ^5 := (inv_mul_cancel₀ hδ5.ne').symm
      _ ≤ (K:ℝ)*δ^5 := by gcongr
  have hK2 : (K:ℝ)*δ^5 ≤ 2 := by
    have : (K:ℝ) ≤ (δ^5)⁻¹ + 1 := (hK ▸ Nat.ceil_lt_add_one (by positivity)).le
    have hδ5' : δ^5 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    calc (K:ℝ)*δ^5 ≤ ((δ^5)⁻¹ + 1)*δ^5 := by gcongr
      _ = 1 + δ^5 := by rw [add_mul, inv_mul_cancel₀ hδ5.ne', one_mul]
      _ ≤ 2 := by linarith
  have hKs : (K:ℝ) ≤ 2*s^10 := by
    have e5 : (K:ℝ) = ((K:ℝ)*δ^5)*s^10 := by
      calc (K:ℝ) = (K:ℝ)*(δ*s^2)^5 := by rw [hδs2, one_pow, mul_one]
        _ = ((K:ℝ)*δ^5)*s^10 := by ring
    rw [e5]; gcongr
  have e2 : (δ^2)⁻¹ = s^4 := by
    calc (δ^2)⁻¹ = (δ^2)⁻¹*(δ*s^2)^2 := by rw [hδs2, one_pow, mul_one]
      _ = ((δ^2)⁻¹*δ^2)*s^4 := by ring
      _ = s^4 := by rw [inv_mul_cancel₀ (by positivity), one_mul]
  have h4 : 1 ≤ s^4 := one_le_pow₀ hs1
  have hLh1 : s^4 ≤ (Lh:ℝ) := by
    have : (δ^2)⁻¹ ≤ (Lh:ℝ) := hLh ▸ Nat.le_ceil _
    linarith
  have hLh2 : (Lh:ℝ) ≤ 2*s^4 := by
    have : (Lh:ℝ) ≤ (δ^2)⁻¹ + 1 := (hLh ▸ Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hLhδ : 2*δ⁻¹ ≤ (Lh:ℝ) := by
    rw [hδi]
    refine le_trans ?_ hLh1
    have : 2 ≤ s^2 := by nlinarith
    calc 2*s^2 ≤ s^2*s^2 := by gcongr
      _ = s^4 := by ring
  have hU'1 : 0 < 1 + U₀ := by linarith
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  obtain ⟨hbM,-⟩ := hband M hM
  have hcell : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
      |δ⁻¹ * cell (bandDensity P W 0 C M) Δ K i k| ≤ 1 := by
    intro i _ k _
    have hcl := RowSum.cell_le hbM hM1 hΔ0 K k i
    rw [abs_mul, abs_of_pos (inv_pos.mpr hδ0)]
    have hq : U₀/(1+U₀) ≤ 1 := by rw [div_le_one hU'1]; linarith
    have hδ3 : δ^3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    calc δ⁻¹ * |cell (bandDensity P W 0 C M) Δ K i k| ≤ δ⁻¹*(U₀*Δ) := by gcongr
      _ = (U₀/(1+U₀))*δ^3*(δ⁻¹*δ) := by rw [hΔ]; ring
      _ ≤ 1*1*1 := by rw [hτv]; gcongr
      _ = 1 := by ring
  -- the bound on the overlaps
  obtain ⟨X,hXdef⟩ : ∃ X : ℝ, X = δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
      |cell (bandDensity P W 0 C M) Δ K i k| := ⟨_,rfl⟩
  obtain ⟨S,hSdef⟩ : ∃ S : ℝ, S = SB (Lh + (rowSupport d M).card * (2*K))
      ((2*Lh+1)*h' * Real.exp X * Y) := ⟨_,rfl⟩
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hZ0 : 0 ≤ (2*(Lh:ℝ)+1)*h' := by positivity
  obtain ⟨hS0,hSle⟩ := hSB (Lh + (rowSupport d M).card * (2*K)) ((2*Lh+1)*h' * Real.exp X * Y)
    (by positivity)
  rw [← hSdef] at hS0 hSle
  have hcard : ((rowSupport d M).card : ℝ) ≤ d*(3*s) :=
    (RowSum.rowSupport_card (by linarith)).trans (by gcongr)
  have hcK : ((rowSupport d M).card : ℝ)*(2*K) ≤ 12*d*s^11 := by
    calc ((rowSupport d M).card : ℝ)*(2*K) ≤ (d*(3*s))*(2*(2*s^10)) :=
          mul_le_mul hcard (by linarith) (by positivity) (by positivity)
      _ = 12*d*s^11 := by ring
  have hXb : X ≤ 12*d*s^11 := by rw [hXdef]; exact (cell_sum_le hδ0 hcell).trans hcK
  have hZb : (2*(Lh:ℝ)+1)*h' ≤ 5*s^5 := by
    calc (2*(Lh:ℝ)+1)*h' ≤ (5*s^4)*1 := by gcongr; linarith
      _ ≤ 5*s^5 := by
          rw [mul_one]
          have : s^4 ≤ s^5 := pow_le_pow_right₀ hs1 (by norm_num)
          linarith
  have hkk : ((Lh + (rowSupport d M).card * (2*K) : ℕ) : ℝ) ≤ (2 + 12*d)*s^11 := by
    push_cast
    have : s^4 ≤ s^11 := pow_le_pow_right₀ hs1 (by norm_num)
    linarith
  have hSb : S ≤ CS*s^(11 + 12) := by
    refine hSle.trans ?_
    have e1 : (2*(Lh:ℝ)+1)*h' * Real.exp X * Y = Real.exp X * Y * ((2*(Lh:ℝ)+1)*h') := by ring
    rw [e1]
    refine (add_le_add le_rfl (log_exp_le hX0 hY hZ0)).trans ?_
    have := hsum (rr := 0) hs1 hM1 hMs (Nat.cast_nonneg _) hkk le_rfl (by positivity) hX0 hXb hZ0 hZb
    linarith
  -- the aperture, the length and the number of dyadic scales
  obtain ⟨η,hηdef⟩ : ∃ η : ℝ, η = min δr 1/(4*s*(1+S)^2) := ⟨_,rfl⟩
  obtain ⟨hη0,hη1,hηδ,hηlog⟩ := heta hs1 hS0 hSb
  rw [← hηdef] at hη0 hη1 hηδ hηlog
  have hηs : η ≤ 1/s := hη1.trans (by rw [div_le_div_iff₀ (by positivity) hs0]; linarith)
  have hη4 : η ≤ 1/4 := hη1.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨V',hWdef⟩ : ∃ W : ℝ, W = Continuation.apertureCost Z p (3*M) (1-η) := ⟨_,rfl⟩
  obtain ⟨hW1,hWlog⟩ := haper hs1 hM1 hMs hη0 (by linarith) hηlog
  rw [← hWdef] at hW1 hWlog
  obtain ⟨L,hLdef⟩ : ∃ L : ℝ, L = (256*Jw + 32*wm + 1)*V'*s^3 := ⟨_,rfl⟩
  have hs3 : 1 ≤ s^3 := one_le_pow₀ hs1
  have hWs : 1 ≤ V'*s^3 := one_le_mul_of_one_le_of_one_le hW1 hs3
  obtain ⟨j,hjdef⟩ : ∃ j : ℕ, j = ⌈Real.logb 2 (V'*s^3)⌉₊ := ⟨_,rfl⟩
  obtain ⟨hj2,hjlog⟩ := dyadic_bounds hWs
  rw [← hjdef] at hj2 hjlog
  -- the conditions of the window
  have hσ0 : 0 ≤ σ := by linarith
  have hσs : 1 ≤ σ*s := le_trans hψs (by gcongr)
  have c1 : 1 ≤ σ^2*s^2 := by
    have := one_le_pow₀ hσs (n := 2)
    rwa [mul_pow] at this
  have c2 : 1 ≤ hψ*σ^2*s^3 := by
    have := mul_le_mul hψs c1 zero_le_one (by positivity)
    calc (1:ℝ) = 1*1 := by ring
      _ ≤ (hψ*s)*(σ^2*s^2) := this
      _ = hψ*σ^2*s^3 := by ring
  have hJ0 : 0 ≤ Jw := by linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    have : 1 ≤ 256*Jw + 32*wm + 1 := by linarith
    calc (1:ℝ) = 1*1*1 := by ring
      _ ≤ (256*Jw + 32*wm + 1)*V'*s^3 := by gcongr
  have c3 : 256*Jw*s ≤ L := by
    rw [hLdef]
    have hs31 : s ≤ s^3 := by
      calc s = s^1 := (pow_one s).symm
        _ ≤ s^3 := pow_le_pow_right₀ hs1 (by norm_num)
    calc 256*Jw*s ≤ (256*Jw + 32*wm + 1)*1*s^3 := by
          rw [mul_one]
          exact mul_le_mul (by linarith) hs31 hs0.le (by positivity)
      _ ≤ (256*Jw + 32*wm + 1)*V'*s^3 := by gcongr
  have hbase : V' + 32*hψ*wm ≤ (256*Jw + 32*wm + 1)*V' := by
    have h1 : hψ*wm ≤ wm*V' := by
      calc hψ*wm ≤ 1*wm := by gcongr
        _ = wm*1 := by ring
        _ ≤ wm*V' := by gcongr
    have h2 : 0 ≤ 256*Jw*V' := by positivity
    linarith
  have c4 : V' + 32*hψ*wm ≤ hψ*L := by
    rw [hLdef]
    have hs2 : 1 ≤ s^2 := one_le_pow₀ hs1
    calc V' + 32*hψ*wm ≤ (256*Jw + 32*wm + 1)*V'*1*1 := by rw [mul_one, mul_one]; exact hbase
      _ ≤ (256*Jw + 32*wm + 1)*V'*(hψ*s)*s^2 := by gcongr
      _ = hψ*((256*Jw + 32*wm + 1)*V'*s^3) := by ring
  have c5 : V' + 32*hψ*wm ≤ hψ*σ^2*L := by
    rw [hLdef]
    calc V' + 32*hψ*wm ≤ (256*Jw + 32*wm + 1)*V'*1 := by rw [mul_one]; exact hbase
      _ ≤ (256*Jw + 32*wm + 1)*V'*(hψ*σ^2*s^3) := by gcongr
      _ = hψ*σ^2*((256*Jw + 32*wm + 1)*V'*s^3) := by ring
  have hcond : 1 - (1-η) ≤ δr/(1 + S)^2 := by rw [sub_sub_cancel]; exact hηδ
  obtain ⟨hwind,hB⟩ := hwin (T := 1-η) (r := s) (L := L) (by linarith) (by linarith) hs1 c1 c2 c3
    (by rw [← hWdef]; exact c4) (by rw [← hWdef]; exact c5)
  have hsc := hsin (Δ := Δ) (δ := δ) (Tap := 1-η) (K := K) (L := Lh) hΔ0 hδ0 hcell hLhδ
    (by linarith) (by linarith) (by rw [← hXdef,← hSdef]; exact hcond)
  rw [← hXdef,← hSdef] at hsc
  rw [← hWdef] at hwind hB
  obtain ⟨bnd,hbnd⟩ : ∃ b : ℝ, b = bound μ₀ 0 1 (bandDensity P W 0 C M) M
      (Continuation.apertureCost Cu pu (3*M) (1/2)) Δ K 0 δ⁻¹ := ⟨_,rfl⟩
  obtain ⟨Gw,hGdef⟩ : ∃ G : ℝ, G = ∑ i ∈ rowSupport d M, ∫ x, |RowSum.g W 0 i x * (1+|x|)| :=
    ⟨_,rfl⟩
  rw [← hbnd, ← hGdef] at hsc
  obtain ⟨V,hVdef⟩ : ∃ V : ℝ, V = 4 * bnd + 2 * (8 / (Real.pi * h') * ((4:ℝ)/((Lh:ℝ)+1)))^2 :=
    ⟨_,rfl⟩
  rw [← hVdef] at hsc
  obtain ⟨hint,hr⟩ := hres hA hwind hK₀ hwidth hM hL1 hB hU₀.le hbM hδ0 hsc j
  -- the weights
  have hG0 : 0 ≤ Gw := by
    rw [hGdef]; exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => abs_nonneg _
  have hGC : Gw ≤ (3*d*Real.pi*A₀*(1+3*‖J‖))*N^2 := by
    rw [hGdef]
    refine (RowSum.weight_integral_le hA hM1).trans ?_
    have hJM := mul_le_mul_of_nonneg_left hMN hJT
    have h1 : 1 + ‖J‖*(3*M) ≤ (1+3*‖J‖)*N := by linarith
    calc (d:ℝ)*(3*M)*(Real.pi*(A₀*(1+‖J‖*(3*M))))
        ≤ d*(3*N)*(Real.pi*(A₀*((1+3*‖J‖)*N))) := by gcongr
      _ = (3*d*Real.pi*A₀*(1+3*‖J‖))*N^2 := by ring
  -- the error of the sine symbol
  have hB1 : 1 ≤ Continuation.apertureCost Cu pu (3*M) (1/2) := by
    unfold Continuation.apertureCost
    have : 0 ≤ 8*Cu*(2*(3*M)/(1-1/2))^pu := by positivity
    linarith
  have hBC : Continuation.apertureCost Cu pu (3*M) (1/2) ≤ (1 + 8*Cu*12^pu)*N^pu := by
    unfold Continuation.apertureCost
    have e : 2*(3*M)/(1-1/2:ℝ) = 12*M := by ring
    rw [e, mul_pow]
    have h1 : M^pu ≤ N^pu := pow_le_pow_left₀ (by linarith) hMN pu
    have h2 : 1 ≤ N^pu := one_le_pow₀ hN1
    have h3 : 8*Cu*(12^pu*M^pu) ≤ 8*Cu*12^pu*N^pu := by
      calc 8*Cu*(12^pu*M^pu) = 8*Cu*12^pu*M^pu := by ring
        _ ≤ 8*Cu*12^pu*N^pu := by gcongr
    linarith
  have hKΔ : 0 < (K:ℝ)*Δ := by
    have hK0 : 0 < (K:ℝ) := by
      refine not_le.mp fun h0 => ?_
      have : (K:ℝ)*δ^5 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hδ5.le
      linarith
    rw [hΔ]; positivity
  have hb := RowSum.bound_le (μ := μ₀) (c := 0) (r := 0) (h := 0) (t := δ⁻¹) (τ := δ⁻¹) hbM hM1
    hU₀.le hB1 le_rfl hΔ0 hKΔ (le_of_eq (abs_of_pos (inv_pos.mpr hδ0)))
  rw [bound_static,← bound_static 1] at hb
  have hsb := hsine (h := 0) hN1 hM1 hMN hδ0 hδ1 hB1 hBC hτv (by ring) hΔ hK1 hK2
  have hbnd' : bnd ≤ Cb*N^(pu+1)*δ := by
    rw [hbnd]
    refine hb.trans (le_trans (le_of_eq ?_) hsb)
    simp
  have hden : 3*s ≤ Real.pi*h'*((Lh:ℝ)+1) := by
    have hπ3 := Real.pi_gt_three
    have hs31 : s ≤ s^3 := by
      calc s = s^1 := (pow_one s).symm
        _ ≤ s^3 := pow_le_pow_right₀ hs1 (by norm_num)
    calc 3*s ≤ 3*s^3 := by gcongr
      _ ≤ 3*((h'*s)*s^3) := by
          have := mul_le_mul_of_nonneg_right h's (by positivity : (0:ℝ) ≤ s^3)
          linarith
      _ = 3*h'*s^4 := by ring
      _ ≤ Real.pi*h'*((Lh:ℝ)+1) := by gcongr; linarith
  have hx : 8 / (Real.pi * h') * ((4:ℝ)/((Lh:ℝ)+1)) ≤ 11/s := by
    have e : 8 / (Real.pi * h') * ((4:ℝ)/((Lh:ℝ)+1)) = 32/(Real.pi*h'*((Lh:ℝ)+1)) := by
      rw [div_mul_div_comm]; ring
    rw [e, div_le_div_iff₀ (by positivity) hs0]
    linarith
  have hx0 : 0 ≤ 8 / (Real.pi * h') * ((4:ℝ)/((Lh:ℝ)+1)) := by positivity
  have hVC : V ≤ (4*Cb+242)*N^(2*(pu+1))/s^2 := by
    rw [hVdef]
    have hx2 := pow_le_pow_left₀ hx0 hx 2
    have hNq : N^(pu+1) ≤ N^(2*(pu+1)) := pow_le_pow_right₀ hN1 (by omega)
    have hNq1 : 1 ≤ N^(2*(pu+1)) := one_le_pow₀ hN1
    calc 4 * bnd + 2 * (8 / (Real.pi * h') * ((4:ℝ)/((Lh:ℝ)+1)))^2
        ≤ 4*(Cb*N^(pu+1)*δ) + 2*(11/s)^2 := by gcongr
      _ = (4*Cb*N^(pu+1) + 242)/s^2 := by rw [hδ]; field_simp; ring
      _ ≤ (4*Cb*N^(2*(pu+1)) + 242*N^(2*(pu+1)))/s^2 := by gcongr; linarith
      _ = (4*Cb+242)*N^(2*(pu+1))/s^2 := by ring
  have hXY : (1+S)^2*(1-(1-η)) ≤ 1/s := by
    rw [sub_sub_cancel, hηdef]
    have e : (1+S)^2*(min δr 1/(4*s*(1+S)^2)) = min δr 1/(4*s) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) hs0]
    have := mul_le_mul_of_nonneg_right (min_le_right δr 1) hs0.le
    linarith
  have hε := eps_le (q := pu+1) (V := V) (X := (1+S)^2) (Y := 1-(1-η)) hG0 hGC hVC hCr
    (sq_nonneg _) (by rw [sub_sub_cancel]; exact hη0.le) hXY hN1 hs1
    (by positivity : (0:ℝ) ≤ 4*Cb+242)
  rw [show pu + 1 + 2 = pu + 3 by ring] at hε
  have hε0 : 0 ≤ Gw * (2 * Real.sqrt V + Cr * (2 + Real.sqrt V) * (1+S)^2 * (1-(1-η))) :=
    mul_nonneg hG0 (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (by rw [sub_sub_cancel]; exact hη0.le)))
  -- the logarithmic sizes
  have hℓ1 : 1 ≤ 1 + Real.log N := by have := Real.log_nonneg hN1; linarith
  have hlη : -Real.log (1-(1-η)) ≤ Cη*e*(1 + Real.log N) := by
    rw [sub_sub_cancel]
    calc -Real.log η ≤ Cη*(1 + Real.log s) := hηlog
      _ ≤ Cη*(e*(1 + Real.log N)) := by gcongr
      _ = Cη*e*(1 + Real.log N) := by ring
  have hlW : Real.log V' ≤ CW*e*(1 + Real.log N) := by
    calc Real.log V' ≤ CW*(1 + Real.log s) := hWlog
      _ ≤ CW*(e*(1 + Real.log N)) := by gcongr
      _ = CW*e*(1 + Real.log N) := by ring
  have hlL : Real.log L ≤ (Real.log (256*Jw + 32*wm + 1) + CW*e + 3*e)*(1 + Real.log N) := by
    rw [hLdef, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    have h1 : Real.log (256*Jw + 32*wm + 1) ≤ Real.log (256*Jw + 32*wm + 1)*(1 + Real.log N) :=
      le_mul_of_one_le_right hlJ hℓ1
    push_cast
    linarith
  have hjC : (j:ℝ) ≤ (2*(CW*e) + 6*e + 1)*(1 + Real.log N) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hjlog
    push_cast at hjlog
    linarith
  -- the price
  have hw4 (x : ℝ) : |(unitFlow : Flows) 0| * (x*Fusion.width site^4) =
      |(unitFlow : Flows) 0| * Fusion.width site^4 * (x*1) := by ring
  refine ⟨hint,hr.trans ((RowSum.price_static hμ' hM1 hA₀ hE₀ hK₀.1 (by linarith) (by linarith) hW1
    hL1 hU₀.le hδ0 hε0).trans ?_)⟩
  rw [hw4, hδ]
  exact hC₀ (by linarith : (1:ℝ) ≤ 3*M) hN1 hs hψ0 hψN hσ0 hM1 hMN (by linarith)
    (by rw [sub_sub_cancel]; exact hη0) (by rw [sub_sub_cancel]; exact hηs) hlη hW1 hlW hL1 hlL
    hj2 hjC hε0 hε (sq_nonneg _) (le_mul_of_one_le_right (sq_nonneg _) hW1)

end Kpz.ThermalPressure.Kernel
