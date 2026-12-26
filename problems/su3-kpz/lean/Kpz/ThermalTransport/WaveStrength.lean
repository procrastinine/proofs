import Kpz.ThermalTransport.WaveOscillator
import Kpz.ThermalTransport.Realization
import Kpz.ThermalCells.SpinBalance
import Kpz.Transport.FiniteLevy

/-!
# The spin sum rule in infinite volume

First hold the spatial wave fixed while both ends of the chain recede.
A second weak limit, now as the length of the wave tends to infinity,
selects one momentum. Bounded continuous minorants suffice in both
limits, even though the oscillator strength itself is unbounded.
-/

noncomputable section

open Matrix Finset MeasureTheory Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

open GibbsLimit
open scoped BoundedContinuousFunction

variable {d : ℕ} [NeZero d] {η : Bond d} {q : One d} {β : ℝ}

def waveSpectrum (G : GibbsLimit η β) (q : One d) (N : ℕ) (k : ℝ) :=
  G.form.spectral.sm (G.form.embed (localWave (spinDensity q) k N))

instance (G : GibbsLimit η β) (q : One d) (N : ℕ) (k : ℝ) :
    IsFiniteMeasure (waveSpectrum G q N k) := by unfold waveSpectrum; infer_instance

lemma fixed_wave (G : GibbsLimit η β) (hc : η.Conserves q) (hq : qᴴ = q)
    (N : ℕ) (k : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ ω, f ω ≤ oscillator |β| ω) :
    ∫ ω, f ω ∂symmetrize (waveSpectrum G q N) k ≤ cost η q * (N * Dk k^2 + 2) := by
  let v := localWave (spinDensity q) k N
  have hH (n : ℕ) : (chainH η n)ᴴ = chainH η n := η.HZ_conjTranspose 0 _
  choose μ hμ ht hi he using fun n : ℕ => finite_rule (hH n) (inBox n 0 v) β
  have := hμ
  have hlim (t : ℝ) : Tendsto (fun n => charFun (μ n) t) atTop
      (𝓝 (charFun (symmetrize (waveSpectrum G q N) k) t)) := by
    rw [charFun_symmetrize,waveSpectrum,waveSpectrum,
      Kpz.Inputs.SpecRes.charFun_sm,Kpz.Inputs.SpecRes.charFun_sm]
    have e : adjoint v = localWave (spinDensity q) (-k) N := by
      rw [show v = _ from rfl,adjoint_wave,adjoint_spin hq]
    rw [← e]
    refine (((G.tendsto_open_pair v v t).add
      ((Complex.continuous_conj.tendsto _).comp (G.tendsto_open_pair (adjoint v) (adjoint v) t))).div_const 2).congr
      (fun n => ?_)
    simp only [ht n,Function.comp_def,openPair,inBox_adjoint]
  refine le_of_tendsto (Kpz.Transport.tendsto_integral_of_charFun hlim f) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hu := (norm_gibbs_le _ _ β (hH n)).trans (wave_bound hc hq k hn)
  rcases le_total 0 β with hb|hb
  · rw [abs_of_nonneg hb] at hf
    refine (integral_mono (f.integrable _) (hi n) hf).trans ?_
    rw [he]
    exact (Complex.re_le_norm _).trans hu
  · rw [abs_of_nonpos hb] at hf
    have hf' (ω : ℝ) : f ω ≤ -oscillator β ω := by
      simpa only [oscillator,neg_mul,neg_div,Real.tanh_neg,mul_neg] using hf ω
    refine (integral_mono (f.integrable _) (hi n).neg hf').trans ?_
    simp only [Pi.neg_apply,integral_neg,he]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hu)

def normalizedWave (G : GibbsLimit η β) (q : One d) (N : ℕ) (k : ℝ) :=
  ENNReal.ofReal ((N:ℝ)⁻¹ * (G.susceptibility q)⁻¹) • symmetrize (waveSpectrum G q N) k

instance (G : GibbsLimit η β) (q : One d) (N : ℕ) (k : ℝ) :
    IsFiniteMeasure (normalizedWave G q N k) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

lemma wave_limit (G : GibbsLimit η β) (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (k t : ℝ) :
    Tendsto (fun n => charFun (normalizedWave G q n k) t) atTop
      (𝓝 (charFun ((G.charge q hc hp).spectrum.symm.S k) t)) := by
  let A := G.charge q hc hp
  have hw (u : ℝ) : Tendsto (fun n : ℕ =>
      charFun (waveSpectrum G q n u) t / (n:ℂ) / G.susceptibility q)
      atTop (𝓝 (charFun (A.spectrum.S u) t)) := by
    simp only [waveSpectrum,Kpz.Inputs.SpecRes.charFun_sm,embed_wave,A,Charge.spectral_spin,
      charge_susceptibility]
    exact (G.equilibrium.wave_limit (G.embed_local (spinDensity q))
      (G.embed_local (spinDensity q)) u t).div_const _
  rw [Spectrum.symm,charFun_symmetrize]
  refine (((hw k).add ((Complex.continuous_conj.tendsto _).comp (hw (-k)))).div_const 2).congr
    (fun n => ?_)
  simp only [normalizedWave,Kpz.Fibre.charFun_smul',ENNReal.toReal_ofReal (by positivity :
    0 ≤ (n:ℝ)⁻¹ * (G.susceptibility q)⁻¹),charFun_symmetrize,Function.comp_def,
    map_div₀,Complex.conj_ofReal,map_natCast,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

theorem spin_minorant (G : GibbsLimit η β) (hc : η.Conserves q) (hq : qᴴ = q)
    (hp : 0 < G.susceptibility q) (k : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ ω, f ω ≤ oscillator |β| ω) :
    ∫ ω, f ω ∂(G.charge q hc hp).spectrum.symm.S k ≤ cost η q / G.susceptibility q * Dk k^2 := by
  have ht : Tendsto (fun n : ℕ => cost η q/G.susceptibility q * (Dk k^2+2/(n:ℝ))) atTop
      (𝓝 (cost η q/G.susceptibility q * Dk k^2)) := by
    simpa using ((tendsto_const_nhds (x:=Dk k^2)).add
      (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)).const_mul
        (cost η q/G.susceptibility q)
  refine le_of_tendsto_of_tendsto (Kpz.Transport.tendsto_integral_of_charFun
    (wave_limit G hc hp k) f) ht ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [normalizedWave,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (fixed_wave G hc hq n k f hf) (by positivity)).trans_eq ?_
  field_simp

end Kpz.ThermalTransport.SumRule
