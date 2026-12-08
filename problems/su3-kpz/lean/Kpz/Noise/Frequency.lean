import Kpz.Noise.Semigroup
import Kpz.Noise.PosDef
import Kpz.Inputs.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod

/-! Proof of lem:noise-pd: `Kpz.Noise.NoisePD`.

* Reality: the antilinear symmetry `Θ` of `Kpz.Noise.Symmetry` commutes with `e^{t𝓛}` and fixes
  the wave, so `F(t) = ⟨e_k, e^{t𝓛} e_k⟩` is real (`corrF_im`).
* Positive definiteness: `e^{t𝓛}` is a contraction semigroup (`Kpz.Noise.Semigroup`), so
  `Kpz.Noise.posDef_semigroup` applies.
* Bochner's theorem (`Kpz.Inputs.bochner`) gives the frequency law `μ_{L,k}`; it is symmetric
  because `F` is real and even.
* The resolvent: `⟨e_k, (w - 𝓛)⁻¹ e_k⟩ = ∫_0^∞ e^{-wt} F(t) dt` (an integration by parts with
  the equation of motion), and `∫_0^∞ e^{-wt} cos(ωt) dt = w / (w² + ω²)`. -/

noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

variable {d L : ℕ}

/-! ### Symmetries of the evolution -/

theorem evolution_hasSum' (J r t : ℝ) (X : Op d L) :
    HasSum (fun n : ℕ => ((t ^ n / n.factorial : ℝ) : ℂ) • (generator J r)^[n] X)
      (evolution J r t X) := by
  rw [evolution_eq]
  exact evolution_hasSum J r t X

theorem evolution_zero (J r : ℝ) (X : Op d L) : evolution J r 0 X = X := by
  rw [evolution_eq, semi_zero, one_apply_eq_self, LinearEquiv.symm_apply_apply]

/-- The antilinear symmetry `Θ` as an additive map. -/
def thetaHom : Op d L →+ Op d L where
  toFun := theta
  map_zero' := by unfold theta; rw [relabel_zero, conjTranspose_zero]
  map_add' X Y := by unfold theta; rw [relabel_add, conjTranspose_add]

theorem continuous_theta : Continuous (theta : Op d L → Op d L) := by
  unfold theta relabel
  exact (continuous_id.matrix_submatrix _ _).matrix_conjTranspose

theorem theta_smul_ofReal (c : ℝ) (X : Op d L) : theta ((c : ℂ) • X) = (c : ℂ) • theta X := by
  unfold theta
  rw [relabel_smul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

theorem theta_iterate [NeZero L] (J r : ℝ) (n : ℕ) (X : Op d L) :
    theta ((generator J r)^[n] X) = (generator J r)^[n] (theta X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, theta_generator]

theorem theta_evolution [NeZero L] (J r t : ℝ) (X : Op d L) :
    theta (evolution J r t X) = evolution J r t (theta X) := by
  have h := (evolution_hasSum' J r t X).map (thetaHom (d := d) (L := L)) continuous_theta
  refine h.unique ?_
  convert evolution_hasSum' J r t (theta X) using 1
  funext n
  change theta _ = _
  rw [theta_smul_ofReal, theta_iterate]

/-- Conjugation by `U^{⊗L}` as a linear map. -/
def conjULin (U : Matrix (Fin d) (Fin d) ℂ) : Op d L →ₗ[ℂ] Op d L where
  toFun := conjU U
  map_add' := conjU_add U
  map_smul' := conjU_smul U

theorem continuous_conjU (U : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (conjU U : Op d L → Op d L) := by
  unfold conjU
  exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem conjU_iterate (U : Matrix (Fin d) (Fin d) ℂ) (J r : ℝ) (n : ℕ) (X : Op d L) :
    conjU U ((generator J r)^[n] X) = (generator J r)^[n] (conjU U X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, conjU_generator]

theorem conjU_evolution (U : Matrix (Fin d) (Fin d) ℂ) (J r t : ℝ) (X : Op d L) :
    conjU U (evolution J r t X) = evolution J r t (conjU U X) := by
  have h := (evolution_hasSum' J r t X).map (conjULin (L := L) U) (continuous_conjU U)
  refine h.unique ?_
  convert evolution_hasSum' J r t (conjU U X) using 1
  funext n
  change conjU U _ = _
  rw [conjU_smul, conjU_iterate]

/-- If `Θ` fixes `e` and `Y`, then `⟨e, Y⟩` is real. -/
theorem ip_im_eq_zero_of_theta {e Y : Op d L} (he : theta e = e) (hY : theta Y = Y) :
    (ip e Y).im = 0 := by
  have h1 : relabel (Equiv.neg (Fin L)) Y = Yᴴ := by
    have := congrArg conjTranspose hY
    unfold theta at this
    rwa [conjTranspose_conjTranspose] at this
  have h2 : relabel (Equiv.neg (Fin L)) eᴴ = e := by
    rw [relabel_conjTranspose]
    exact he
  have h3 : ip e Y = conj (ip e Y) := by
    rw [ip_conj_symm]
    unfold ip
    rw [← ntrace_relabel (Equiv.neg (Fin L)), relabel_mul, h1, h2, ntrace_mul_comm]
  exact Complex.conj_eq_iff_im.1 h3.symm

/-! ### Reduction to a diagonal charge -/

/-- The wave of a nonzero traceless Hermitian charge is unitarily equivalent to the wave of a
diagonal charge. -/
theorem exists_wave_diagonal {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) (n : ℤ) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ), Uᴴ * U = 1 ∧ ∑ b, lam b = 0 ∧
      0 < chiD lam ∧ conjU U (wave L q (waveNumber L n)) = waveD lam (phase L n) := by
  obtain ⟨W, lam, hW, hqW⟩ := exists_diagonalization hq
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.1 hW
  have hWu : Wᴴᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hW'
  have hdiag : Wᴴ * q * Wᴴᴴ = diagonal fun b => (lam b : ℂ) := by
    rw [conjTranspose_conjTranspose, hqW]
    simp only [Matrix.mul_assoc]
    rw [hW, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hlam : ∑ b, lam b = 0 := by
    have h1 : trace (diagonal fun b => (lam b : ℂ)) = 0 := by
      rw [← hdiag, conjTranspose_conjTranspose, trace_mul_comm, ← Matrix.mul_assoc, hW',
        Matrix.one_mul, hqt]
    rw [trace_diagonal] at h1
    exact_mod_cast h1
  have hχ : 0 < chiD lam := by
    have hne : ∃ b, lam b ≠ 0 := by
      by_contra h
      push Not at h
      apply hq0
      rw [hqW]
      have : (diagonal fun b => (lam b : ℂ)) = 0 := by
        ext i j
        rw [diagonal_apply]
        split_ifs <;> simp [h]
      rw [this, Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨b, hb⟩ := hne
    unfold chiD
    have hd : (0 : ℝ) < d := by exact_mod_cast b.pos
    refine div_pos ?_ hd
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun i _ => sq_nonneg (lam i)) (Finset.mem_univ b))
  refine ⟨Wᴴ, lam, hWu, hlam, hχ, ?_⟩
  rw [conjU_wave hWu, hdiag, wave_diagonal]

/-! ### The correlation function -/

theorem corrF_diagonal {q : Matrix (Fin d) (Fin d) ℂ} {U : Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → ℝ} (hU : Uᴴ * U = 1) {n : ℤ}
    (hw : conjU U (wave L q (waveNumber L n)) = waveD lam (phase L n)) (J r t : ℝ) :
    corrF L q J r (waveNumber L n) t
      = ip (waveD lam (phase L n) : Op d L) (evolution J r t (waveD lam (phase L n))) := by
  unfold corrF
  rw [← ip_conjU hU, conjU_evolution, hw]

theorem corrF_im {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0) (hqt : trace q = 0)
    (hL : 0 < L) (J r : ℝ) (n : ℤ) (t : ℝ) : (corrF L q J r (waveNumber L n) t).im = 0 := by
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨U, lam, hU, -, -, hw⟩ := exists_wave_diagonal (L := L) hq hq0 hqt n
  rw [corrF_diagonal hU hw]
  have he := theta_waveD (L := L) lam (isChar_phase n)
  exact ip_im_eq_zero_of_theta he (by rw [theta_evolution, he])

theorem corrF_zero {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (hq0 : q ≠ 0) (hqt : trace q = 0)
    (hL : 0 < L) (J r : ℝ) (n : ℤ) : corrF L q J r (waveNumber L n) 0 = 1 := by
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨U, lam, hU, hlam, hχ, hw⟩ := exists_wave_diagonal (L := L) hq hq0 hqt n
  rw [corrF_diagonal hU hw, evolution_zero, ip_waveD_self lam hlam hχ (isChar_phase n)]

/-- The number of configurations as a real number. -/
def nconf (d L : ℕ) : ℝ := (d : ℝ) ^ L

theorem nconf_pos {q : Matrix (Fin d) (Fin d) ℂ} (hq0 : q ≠ 0) : 0 < nconf d L := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd (Subsingleton.elim q 0) hq0
    · exact h
  unfold nconf
  positivity

theorem corrF_eq_inner (L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (J r k t : ℝ) :
    corrF L q J r k t = ⟪opEquiv (wave L q k : Op d L), semi J r t (opEquiv (wave L q k))⟫_ℂ
      / (nconf d L : ℂ) := by
  unfold corrF nconf
  rw [ip_eq_inner, opEquiv_evolution]
  push_cast
  rfl

/-! ### The Laplace transform -/

theorem tendsto_exp_neg_mul (w : ℝ) (hw : 0 < w) :
    Tendsto (fun t : ℝ => Real.exp (-w * t)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hw)
  refine h.congr fun t => ?_
  simp [neg_mul]

/-- `⟨x, y⟩ = ∫_0^∞ e^{-wt} ⟨x, e^{t𝓛} x⟩ dt` when `(w - 𝓛) y = x`. -/
theorem laplace_semi (J r : ℝ) (hr : 0 < r) (w : ℝ) (hw : 0 < w) (x y : Crd d L)
    (hy : genE J r y = (w : ℂ) • y - x) :
    ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-w * t) : ℂ) * ⟪x, semi J r t x⟫_ℂ = ⟪x, y⟫_ℂ := by
  set g : ℝ → ℂ := fun t => (Real.exp (-w * t) : ℂ) * ⟪x, semi J r t y⟫_ℂ with hg
  have hexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Real.exp (-w * t) : ℂ))
      (((Real.exp (-w * t) * (-w)) : ℝ) : ℂ) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul (-w)).exp
    simp only [id, mul_one] at h
    exact h.ofReal_comp
  have hder : ∀ t, HasDerivAt g (-((Real.exp (-w * t) : ℂ) * ⟪x, semi J r t x⟫_ℂ)) t := by
    intro t
    have h2 : HasDerivAt (fun t => ⟪x, semi J r t y⟫_ℂ)
        (⟪x, genE J r (semi J r t y)⟫_ℂ + ⟪(0 : Crd d L), semi J r t y⟫_ℂ) t :=
      (hasDerivAt_const t x).inner ℂ (hasDerivAt_semi J r t y)
    have := (hexp t).mul h2
    convert this using 1
    rw [semi_comm_apply, hy, map_sub, map_smul, inner_sub_right, inner_smul_right, inner_zero_left,
      add_zero]
    push_cast
    ring
  have hbound : ∀ t : ℝ, 0 ≤ t → ∀ z : Crd d L,
      ‖(Real.exp (-w * t) : ℂ) * ⟪x, semi J r t z⟫_ℂ‖ ≤ Real.exp (-w * t) * (‖x‖ * ‖z‖) := by
    intro t ht z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    gcongr
    calc ‖⟪x, semi J r t z⟫_ℂ‖ ≤ ‖x‖ * ‖semi J r t z‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖z‖ := by gcongr; exact norm_semi_le J r hr ht z
  have hcontf : Continuous fun t : ℝ => (Real.exp (-w * t) : ℂ) * ⟪x, semi J r t x⟫_ℂ :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      continuous_id))).mul (continuous_const.inner (continuous_semi J r x))
  have hint : IntegrableOn (fun t : ℝ => -((Real.exp (-w * t) : ℂ) * ⟪x, semi J r t x⟫_ℂ))
      (Set.Ioi 0) := by
    refine Integrable.neg ?_
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hw).mul_const (‖x‖ * ‖x‖))
      hcontf.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact hbound t (le_of_lt ht) x
  have htend : Tendsto g atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul w hw).mul_const (‖x‖ * ‖y‖)
    rw [zero_mul] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hbound t ht y
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := g) (a := 0) (m := 0)
    (hder 0).continuousAt.continuousWithinAt (fun t _ => hder t) hint htend
  rw [integral_neg, zero_sub] at h
  have h' := neg_inj.1 h
  rw [h', hg]
  simp [semi_zero]

/-- `∫_0^∞ e^{-wt} cos(ωt) dt = w / (w² + ω²)`. -/
theorem laplace_cos (w : ℝ) (hw : 0 < w) (ω : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-w * t) * Real.cos (ω * t) = w / (w ^ 2 + ω ^ 2) := by
  set a : ℂ := -(w : ℂ) + (ω : ℂ) * Complex.I with ha
  have hre : a.re < 0 := by simp [ha, hw]
  have h1 := integral_exp_mul_complex_Ioi hre 0
  have h2 : ∀ t : ℝ, Real.exp (-w * t) * Real.cos (ω * t) = (Complex.exp (a * t)).re := by
    intro t
    rw [Complex.exp_re]
    simp [ha]
  simp_rw [h2]
  have h3 := integral_re (integrableOn_exp_mul_complex_Ioi hre 0)
  simp only [RCLike.re_to_complex] at h3
  rw [h3, h1]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div, Complex.neg_re, Complex.div_re]
  simp [ha, Complex.normSq]
  field_simp

/-! ### lem:noise-pd -/

/-- **lem:noise-pd**. -/
theorem noisePD : NoisePD := by
  intro d L q hq hq0 hqt hL J r hr n
  set k := waveNumber L n with hk
  set F : ℝ → ℂ := fun t => corrF L q J r k t with hF
  set x : Crd d L := opEquiv (wave L q k : Op d L) with hx
  have hD := nconf_pos (L := L) hq0
  have hreal : ∀ t, (F t).im = 0 := corrF_im hq hq0 hqt hL J r n
  have hF0 : F 0 = 1 := corrF_zero hq hq0 hqt hL J r n
  have hFx : ∀ t, F t = ⟪x, semi J r t x⟫_ℂ / (nconf d L : ℂ) := fun t => corrF_eq_inner L q J r k t
  have hFx' : ∀ t, ⟪x, semi J r t x⟫_ℂ = (nconf d L : ℂ) * F t := fun t => by
    rw [hFx t, mul_div_cancel₀ _ (by exact_mod_cast hD.ne')]
  -- continuity
  have hcont : Continuous fun t : ℝ => F |t| := by
    have : (fun t : ℝ => F |t|) = fun t => ⟪x, semi J r |t| x⟫_ℂ / (nconf d L : ℂ) :=
      funext fun t => hFx |t|
    rw [this]
    exact (continuous_const.inner ((continuous_semi J r x).comp continuous_abs)).div_const _
  -- positive definiteness
  have hpd : ∀ (m : ℕ) (z : Fin m → ℂ) (t : Fin m → ℝ),
      0 ≤ (∑ i, ∑ j, z i * star (z j) * F |t i - t j|).re ∧
      (∑ i, ∑ j, z i * star (z j) * F |t i - t j|).im = 0 := by
    intro m z t
    have h := posDef_semigroup (semi (d := d) (L := L) J r) (semi_zero J r)
      (fun s t _ _ => semi_add J r s t) (fun t ht => opNorm_semi_le J r hr ht) x m z t
    simp only [] at h
    have e : ∀ u : ℝ, F |u| = (if 0 ≤ u then ⟪x, semi J r u x⟫_ℂ
        else conj ⟪x, semi J r (-u) x⟫_ℂ) / (nconf d L : ℂ) := by
      intro u
      split_ifs with hu
      · rw [abs_of_nonneg hu, hFx]
      · rw [abs_of_neg (not_le.1 hu), hFx' (-u), map_mul, Complex.conj_ofReal,
          Complex.conj_eq_iff_im.2 (hreal (-u)), mul_div_cancel_left₀ _
            (by exact_mod_cast hD.ne')]
    simp only [e, mul_div_assoc', ← Finset.sum_div]
    rw [show (nconf d L : ℂ) = ((nconf d L : ℝ) : ℂ) from rfl, Complex.div_ofReal_re,
      Complex.div_ofReal_im, h.2, zero_div]
    exact ⟨div_nonneg h.1 hD.le, rfl⟩
  -- Bochner's theorem
  obtain ⟨μ, hfin, hμ⟩ := Kpz.Inputs.bochner (fun t => F |t|) hcont fun m z t => by
    simpa only [Complex.star_def] using hpd m z t
  have hprob : IsProbabilityMeasure μ := by
    have h0 := hμ 0
    rw [charFun_zero, abs_zero, hF0] at h0
    have h1 : μ.real Set.univ = 1 := by exact_mod_cast h0
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
    change ENNReal.ofReal (μ.real Set.univ) = 1
    rw [h1, ENNReal.ofReal_one]
  have hcos : ∀ t : ℝ, 0 ≤ t → F t = ((∫ ω, Real.cos (ω * t) ∂μ : ℝ) : ℂ) := by
    intro t ht
    have h1 := hμ t
    rw [abs_of_nonneg ht, charFun_apply_real] at h1
    have hint : Integrable (fun ω : ℝ => Complex.exp (t * ω * Complex.I)) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun ω => by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have h3 := integral_re hint
    simp only [RCLike.re_to_complex] at h3
    have h2 : (F t).re = ∫ ω, Real.cos (ω * t) ∂μ := by
      rw [← h1, ← h3]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only []
      rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]
    apply Complex.ext
    · rw [h2, Complex.ofReal_re]
    · rw [hreal, Complex.ofReal_im]
  refine ⟨hreal, hF0, hcont, hpd, μ, hprob, ?_, hcos, ?_⟩
  · -- symmetry
    have hneg : (fun ω : ℝ => -ω) = fun ω => (-1 : ℝ) * ω := funext fun ω => by ring
    apply Measure.ext_of_charFun
    funext t
    rw [hneg, charFun_map_mul, hμ, hμ]
    simp only [neg_one_mul, abs_neg]
  · -- the resolvent
    intro w hw Y hY
    set y : Crd d L := opEquiv Y with hy
    have hgen : genE J r y = (w : ℂ) • y - x := by
      have := congrArg opEquiv hY
      rw [map_sub, map_smul] at this
      rw [hy, genE_apply, hx, ← this]
      abel
    have hlap := laplace_semi J r hr w hw x y hgen
    have hip : ip (wave L q k) Y = ⟪x, y⟫_ℂ / (nconf d L : ℂ) := by
      rw [ip_eq_inner]; unfold nconf; push_cast; rfl
    rw [hip, ← hlap]
    have e1 : ∀ t ∈ Set.Ioi (0 : ℝ), (Real.exp (-w * t) : ℂ) * ⟪x, semi J r t x⟫_ℂ
        = (nconf d L : ℂ) * ((Real.exp (-w * t) * ∫ ω, Real.cos (ω * t) ∂μ : ℝ) : ℂ) := by
      intro t ht
      rw [hFx', hcos t (le_of_lt ht)]
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast hD.ne'), integral_complex_ofReal]
    congr 1
    -- Fubini
    have e2 : ∀ t : ℝ, Real.exp (-w * t) * ∫ ω, Real.cos (ω * t) ∂μ
        = ∫ ω, Real.exp (-w * t) * Real.cos (ω * t) ∂μ := fun t => (integral_const_mul _ _).symm
    simp_rw [e2]
    rw [integral_integral_swap]
    · exact integral_congr_ae (Eventually.of_forall fun ω => laplace_cos w hw ω)
    · refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hw).mul_prod
        (integrable_const (1 : ℝ))) (by fun_prop) (Eventually.of_forall fun p => ?_)
      change |Real.exp (-w * p.1) * Real.cos (p.2 * p.1)| ≤ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

end Kpz.Noise
