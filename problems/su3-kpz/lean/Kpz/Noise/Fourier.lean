import Kpz.Noise.Translate
import Kpz.Noise.Frequency
import Mathlib.Analysis.Normed.Group.Tannery

/-! The infinite-volume wave correlation `F_∞(k, t) = Σ_x e^{ikx} c_t(x)` (thm:noise-diffusion (ii)).

By the Fourier-series formula of `Kpz.Noise.Translate` and dominated convergence for series (the
correlations are bounded by the summable `e^{ρt} (ρt)^{|x|} / |x|!` uniformly in the ring length),
`F_L(k_L, t) → F_∞(k, t)` whenever the wave numbers `k_L = 2πn_L/L` tend to `k`
(`tendsto_corrF_infF`). Since `|F_L| ≤ 1` (lem:noise-pd), also `|F_∞| ≤ 1` (`norm_infF_le_one`).
`F_∞(·, t)` is continuous (`continuous_infF`). -/

noncomputable section
open Matrix Finset Filter Topology MeasureTheory

namespace Kpz.Noise

variable {d : ℕ}

/-- The infinite-volume wave correlation `F_∞(k, t) = Σ_x e^{ikx} c_t(x)`. -/
def infF (d : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (J r k t : ℝ) : ℂ :=
  ∑' x : ℤ, Complex.exp (Complex.I * k * x) * infCorr d q J r t x

theorem norm_cexp_I_mul (k : ℝ) (x : ℤ) : ‖Complex.exp (Complex.I * k * x)‖ = 1 := by
  rw [show Complex.I * k * x = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_infF {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun k : ℝ => infF d q J r k t := by
  refine continuous_tsum (fun x => by fun_prop) (summable_norm_infCorr (J := J) hq hq0 hqt hr ht)
    fun x k => ?_
  rw [norm_mul, norm_cexp_I_mul, one_mul]

/-- The wave numbers `2π⌊kL/2π⌋/L`, which tend to `k`. -/
def nSeq (k : ℝ) (L : ℕ) : ℤ := ⌊k * L / (2 * Real.pi)⌋

theorem tendsto_waveNumber_nSeq (k : ℝ) :
    Tendsto (fun L : ℕ => waveNumber L (nSeq k L)) atTop (𝓝 k) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpi := Real.pi_pos
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)))
  rw [eventually_atTop]
  refine ⟨1, fun L hL => ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold waveNumber nSeq
  set a := k * L / (2 * Real.pi) with ha
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have hk : k = 2 * Real.pi * a / L := by rw [ha]; field_simp
  rw [hk, ← sub_div, ← mul_sub, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hL',
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hab : |(⌊a⌋ : ℝ) - a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hab) hL'.le

/-- **`F_L(k_L, t) → F_∞(k, t)`** when the wave numbers `k_L = 2πn_L/L` tend to `k`. -/
theorem tendsto_corrF_infF {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) {k : ℝ} {n : ℕ → ℤ}
    (hn : Tendsto (fun L => waveNumber L (n L)) atTop (𝓝 k)) :
    Tendsto (fun L : ℕ => corrF L q J r (waveNumber L (n L)) t) atTop (𝓝 (infF d q J r k t)) := by
  have : NeZero d := neZero_of_ne_zero hq0
  set f : ℕ → ℤ → ℂ := fun L x => if x ∈ ringWindow L then
    Complex.exp (Complex.I * waveNumber L (n L) * x) * ringCorr d L q J r t x else 0 with hf
  have heq : ∀ L : ℕ, 1 ≤ L → corrF L q J r (waveNumber L (n L)) t = ∑' x, f L x := by
    intro L hL
    have : NeZero L := ⟨by omega⟩
    rw [corrF_eq_tsum hq hq0]
    simp only [hf, ringCorr_eq_corrL]
  refine Tendsto.congr' (eventually_atTop.2 ⟨1, fun L hL => (heq L hL).symm⟩) ?_
  refine tendsto_tsum_of_dominated_convergence (bound := bnd (lrRate J r * t))
    (summable_bnd _) (fun x => ?_) (Eventually.of_forall fun L x => ?_)
  · have hexp : Tendsto (fun L : ℕ => Complex.exp (Complex.I * waveNumber L (n L) * x)) atTop
        (𝓝 (Complex.exp (Complex.I * k * x))) := by
      have h1 := ((Complex.continuous_ofReal.tendsto k).comp hn).const_mul Complex.I
      have h2 := (h1.mul_const (x : ℂ))
      exact (Complex.continuous_exp.tendsto _).comp h2
    have hlim := hexp.mul (tendsto_infCorr (J := J) hq hq0 hqt hr ht x)
    refine hlim.congr' (eventually_atTop.2 ⟨(2 * |x| + 1).toNat, fun L hL => ?_⟩)
    have hx : x ∈ ringWindow L := mem_window_of_le (by omega)
    simp only [hf, ite_eq_left hx]
  · simp only [hf]
    split_ifs with hx
    · have hxL := abs_le_of_mem_window hx
      have hL : 0 < L := by
        rw [mem_window] at hx
        omega
      have : NeZero L := ⟨hL.ne'⟩
      rw [norm_mul, norm_cexp_I_mul, one_mul, ringCorr_eq_corrL]
      exact norm_corrL_le_bnd hq hq0 hqt hr ht hxL
    · rw [norm_zero]
      exact bnd_nonneg (mul_nonneg (lrRate_nonneg J r) ht) x

/-- `|F_L(k, t)| ≤ 1` (lem:noise-pd). -/
theorem norm_corrF_le_one {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {L : ℕ} (hL : 0 < L) {J r : ℝ} (hr : 0 < r) (n : ℤ) {t : ℝ}
    (ht : 0 ≤ t) : ‖corrF L q J r (waveNumber L n) t‖ ≤ 1 := by
  obtain ⟨_, _, _, _, μ, hμ, _, hcos, _⟩ := noisePD d L q hq hq0 hqt hL J r hr n
  rw [hcos t ht, Complex.norm_real]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun ω => Real.cos (ω * t))
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rwa [probReal_univ, mul_one] at h

/-- `|F_∞(k, t)| ≤ 1`. -/
theorem norm_infF_le_one {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) {J r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (k : ℝ) :
    ‖infF d q J r k t‖ ≤ 1 :=
  le_of_tendsto (tendsto_corrF_infF hq hq0 hqt hr ht (tendsto_waveNumber_nSeq k)).norm
    (eventually_atTop.2 ⟨1, fun _ hL => norm_corrF_le_one hq hq0 hqt hL hr _ ht⟩)

end Kpz.Noise
