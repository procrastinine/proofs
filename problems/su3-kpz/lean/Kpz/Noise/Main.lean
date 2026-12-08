import Kpz.Noise.Corrector
import Kpz.Noise.Symmetry
import Kpz.Noise.Tensor
import Mathlib.Analysis.Matrix.Spectrum

/-! Proof of the resolvent identity of thm:noise-diffusion:
`Kpz.Noise.NoiseDiffusion` and `Kpz.Noise.NoiseDiffusionLimit`.

The charge is diagonalized by a change of the one-site basis (`Kpz.Noise.Tensor`). For a diagonal
charge the abstract Schur complement and variational bound (`Kpz.Noise.schur_variational`) are
applied to the gradient form of the generator (`Kpz.Noise.generator_eq`), with the wave
properties of `Kpz.Noise.Charge`, the reality of the resolvent matrix element
(`Kpz.Noise.ip_waveD_resolvent_im`) and the corrector of `Kpz.Noise.exists_corrector`. The
absolute constant obtained is `C = 8`. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

open HilbertSchmidt

variable {d L : ℕ}

theorem kappa_eq [NeZero L] (hL : 2 ≤ L) (n : ℤ) :
    kappa (waveNumber L n) = ‖1 - phase L n 1‖ := by
  unfold kappa phase
  rw [val_one_of_two_le hL]
  simp

theorem phase_one_ne_one [NeZero L] (hL : 2 ≤ L) {n : ℤ} (hn : ¬ (L : ℤ) ∣ n) :
    1 - phase L n 1 ≠ 0 := by
  intro h
  have h1 : phase L n 1 = 1 := (sub_eq_zero.1 h).symm
  unfold phase at h1
  rw [val_one_of_two_le hL, Nat.cast_one, mul_one, Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  apply hn
  refine ⟨m, ?_⟩
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold waveNumber at hm
  push_cast at hm
  have h2 : (n : ℂ) = (L : ℂ) * (m : ℂ) := by
    have h4 : Complex.I * (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero hpi)
    have h3 : Complex.I * (2 * Real.pi) * ((n : ℂ) - L * m) = 0 := by
      have h5 : Complex.I * (2 * Real.pi * n / L) * L = m * (2 * Real.pi * Complex.I) * L := by
        rw [hm]
      rw [mul_assoc, div_mul_cancel₀ _ hL0] at h5
      linear_combination h5
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h4)
  exact_mod_cast h2

theorem diffusionConstant_eq (J r : ℝ) (hr : r ≠ 0) :
    diffusionConstant J r = r * (1 + (J / r) ^ 2) := by
  unfold diffusionConstant
  field_simp

/-- thm:noise-diffusion for a diagonal charge, with the constant `C = 8`. -/
theorem diffusion_diagonal (lam : Fin d → ℝ) (hlam : ∑ b, lam b = 0) (hχ : 0 < chiD lam)
    (J r : ℝ) (hr : 0 < r) (n : ℤ) (hn : ¬ (L : ℤ) ∣ n)
    (hL : 2 * ⌊1 / kappa (waveNumber L n)⌋₊ + 2 < L) (s : ℝ) (hs : 0 < s) (Y : Op d L)
    (hY : ((s * diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) • Y
      - generator J r Y = waveD lam (phase L n)) :
    ∃ Δ : ℝ,
      ((diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) *
        ip (waveD lam (phase L n)) Y = ((1 / (1 + s - Δ) : ℝ) : ℂ) ∧
      0 ≤ Δ ∧
      Δ ≤ min ((J / r) ^ 2 / (1 + (J / r) ^ 2))
        (8 * (1 + s) * (J / r) ^ 2 * kappa (waveNumber L n)) := by
  have hL2 : 2 ≤ L := by omega
  have : NeZero L := ⟨by omega⟩
  have hφ : IsChar (phase L n) := isChar_phase n
  have hδ : 1 - phase L n 1 ≠ 0 := phase_one_ne_one hL2 hn
  have hκφ : kappa (waveNumber L n) = ‖1 - phase L n 1‖ := kappa_eq hL2 n
  have hκ : 0 < kappa (waveNumber L n) := by rw [hκφ]; exact norm_pos_iff.2 hδ
  set κ : ℝ := kappa (waveNumber L n) with hκdef
  set a : ℝ := J / r with ha
  set φ : Fin L → ℂ := phase L n with hφdef
  set e : Op d L := waveD lam φ with hedef
  have ha2 : 0 < 1 + a ^ 2 := by positivity
  have hD : diffusionConstant J r = r * (1 + a ^ 2) := diffusionConstant_eq J r hr.ne'
  have hDpos : 0 < diffusionConstant J r := by rw [hD]; positivity
  -- the wave
  have hee : ip e e = 1 := ip_waveD_self lam hlam hχ hφ
  have he : ‖e‖ = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by rw [norm_sq_eq_ip, hee]; rfl
    have h2 := norm_nonneg e
    nlinarith
  have heig : gradS (grad e) = ((‖1 - φ 1‖ ^ 2 : ℝ) : ℂ) • e := gradS_grad_waveD hL2 lam hφ
  have hvh : ⟪grad e, tw a (grad e)⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [tw_grad_waveD hL2 a lam hφ, grad_apply, waveD_sub_conj hL2 lam hφ, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_eq_ip, inner_eq_ip]
    unfold qd
    rw [ip_diagonal_Fp, ip_diagonal_Fp]
    simp
  -- the rescaled equation
  set w : ℝ := s * (1 + a ^ 2) * κ ^ 2 with hwdef
  have hw : 0 < w := by positivity
  have hw' : 0 < s * diffusionConstant J r * κ ^ 2 := by positivity
  have hY' : (w : ℂ) • ((r : ℂ) • Y) + gradS (grad ((r : ℂ) • Y) - tw a (grad ((r : ℂ) • Y)))
      = e := by
    rw [← hY, generator_eq J r hr.ne' Y, map_smul, map_smul, ← smul_sub, map_smul, smul_smul,
      neg_smul, sub_neg_eq_add]
    congr 2
    rw [hD, hwdef]
    push_cast
    ring
  have hreal : (⟪e, (r : ℂ) • Y⟫_ℂ).im = 0 := by
    rw [inner_smul_right, inner_eq_ip, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      ip_waveD_resolvent_im J r hr _ hw' lam hφ Y hY]
    ring
  obtain ⟨M, hg, hM0, hMa, hf⟩ := schur_variational grad gradS (tw a) a grad_adjoint (tw_skew a)
    (tw_sq a) e he (1 - φ 1) hδ heig hvh w hw ((r : ℂ) • Y) hY' hreal
  rw [← hκφ] at hg
  rw [inner_smul_right, inner_eq_ip] at hg
  have hden : 0 < w + κ ^ 2 * (1 + M) := by positivity
  have hden2 : 0 < s * (1 + a ^ 2) + 1 + M := by positivity
  refine ⟨(a ^ 2 - M) / (1 + a ^ 2), ?_, div_nonneg (by linarith) ha2.le, le_min ?_ ?_⟩
  · -- the identity
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hip : ip e Y = ((1 / (w + κ ^ 2 * (1 + M)) / r : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, ← hg, mul_div_cancel_left₀ _ hr']
    rw [hip, ← Complex.ofReal_mul]
    congr 1
    rw [hD, hwdef]
    have h1 : 1 + s - (a ^ 2 - M) / (1 + a ^ 2) = (s * (1 + a ^ 2) + 1 + M) / (1 + a ^ 2) := by
      field_simp; ring
    have h2 : s * (1 + a ^ 2) * κ ^ 2 + κ ^ 2 * (1 + M) = κ ^ 2 * (s * (1 + a ^ 2) + 1 + M) := by
      ring
    rw [h1, h2]
    field_simp
  · -- `Δ ≤ a²/(1+a²)`
    exact div_le_div_of_nonneg_right (by linarith) ha2.le
  · -- `Δ ≤ 8 (1+s) a² κ`
    rw [div_le_iff₀ ha2]
    rcases le_or_gt κ 1 with hκ1 | hκ1
    · -- the corrector
      set R : ℕ := ⌊1 / κ⌋₊ with hRdef
      have hR1 : 1 ≤ R := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hκ, one_mul]; exact hκ1)
      have hRL : R + 2 ≤ L := by omega
      have hRle : (R : ℝ) ≤ 1 / κ := Nat.floor_le (by positivity)
      have hRgt : 1 / κ < R + 1 := Nat.lt_floor_add_one _
      have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
      have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
      have b1 : κ * R ≤ 1 := by
        rw [le_div_iff₀ hκ] at hRle; linarith
      have b2 : 1 < κ * (R + 1) := by
        rw [div_lt_iff₀ hκ] at hRgt; linarith
      have b3 : 3 / (R : ℝ) ≤ 6 * κ := by
        rw [div_le_iff₀ hRpos]
        have := mul_le_mul_of_nonneg_left hR1' hκ.le
        linarith
      have b4 : κ ^ 2 * R ≤ κ := by
        have := mul_le_mul_of_nonneg_left b1 hκ.le
        linarith
      obtain ⟨f, hf0, hf1, hf2⟩ := exists_corrector a lam hlam hχ hφ hδ hR1 hRL
      have h1 := hf f hf0
      rw [← hκφ] at hf1
      have h2 : ‖grad f - (1 - φ 1)⁻¹ • tw a (grad e)‖ ^ 2 ≤ a ^ 2 * (8 * κ) := by
        refine hf1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg a))
        linarith
      have h3 : w * ‖f‖ ^ 2 ≤ s * (1 + a ^ 2) * a ^ 2 * κ := by
        have : w * ‖f‖ ^ 2 ≤ w * (a ^ 2 * R) := mul_le_mul_of_nonneg_left hf2 hw.le
        refine this.trans ?_
        rw [hwdef]
        have h5 : 0 ≤ s * (1 + a ^ 2) * a ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left b4 h5
        linarith
      have h4 : (1 + a ^ 2) * ‖grad f - (1 - φ 1)⁻¹ • tw a (grad e)‖ ^ 2
          ≤ (1 + a ^ 2) * (a ^ 2 * (8 * κ)) := mul_le_mul_of_nonneg_left h2 ha2.le
      have h6 : 0 ≤ s * (a ^ 2 * κ) * (1 + a ^ 2) := by positivity
      linarith
    · have h1 : 0 ≤ a ^ 2 * a ^ 2 := by positivity
      have h2 : 0 ≤ a ^ 2 * (κ - 1) := mul_nonneg (sq_nonneg a) (by linarith)
      have h3 : 0 ≤ s * (a ^ 2 * κ) * (1 + a ^ 2) := by positivity
      have h4 : 0 ≤ a ^ 2 * κ * (1 + a ^ 2) := by positivity
      have h5 : 0 ≤ a ^ 2 * a ^ 2 * κ := by positivity
      linarith

/-- A Hermitian matrix is diagonal in an orthonormal basis, with real eigenvalues. -/
theorem exists_diagonalization {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) :
    ∃ (W : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ),
      Wᴴ * W = 1 ∧ q = W * (diagonal fun b => (lam b : ℂ)) * Wᴴ := by
  have hH : q.IsHermitian := hq
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ), hH.eigenvalues, ?_, ?_⟩
  · have := mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose] at this
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this

/-- thm:noise-diffusion, the resolvent identity, with the constant `C = 8`. -/
theorem noise_diffusion_explicit (d L : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (hq : qᴴ = q)
    (hq0 : q ≠ 0) (hqt : trace q = 0) (J r : ℝ) (hr : 0 < r) (n : ℤ) (hn : ¬ (L : ℤ) ∣ n)
    (hL : 2 * ⌊1 / kappa (waveNumber L n)⌋₊ + 2 < L) (s : ℝ) (hs : 0 < s) :
    Function.Bijective (fun Y : Op d L =>
        ((s * diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) • Y
          - generator J r Y) ∧
      ∀ Y : Op d L,
        ((s * diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) • Y
          - generator J r Y = wave L q (waveNumber L n) →
        ∃ Δ : ℝ,
          ((diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) *
            ip (wave L q (waveNumber L n)) Y = ((1 / (1 + s - Δ) : ℝ) : ℂ) ∧
          0 ≤ Δ ∧
          Δ ≤ min ((J / r) ^ 2 / (1 + (J / r) ^ 2))
            (8 * (1 + s) * (J / r) ^ 2 * kappa (waveNumber L n)) := by
  have hL2 : 2 ≤ L := by omega
  have : NeZero L := ⟨by omega⟩
  have hκ : 0 < kappa (waveNumber L n) := by
    rw [kappa_eq hL2 n]; exact norm_pos_iff.2 (phase_one_ne_one hL2 hn)
  have hDpos : 0 < diffusionConstant J r := by
    rw [diffusionConstant_eq J r hr.ne']; positivity
  refine ⟨resolvent_bijective J r hr _ (by positivity), fun Y hY => ?_⟩
  obtain ⟨W, lam, hW, hqW⟩ := exists_diagonalization hq
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.1 hW
  have hWu : Wᴴᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hW'
  have hdiag : Wᴴ * q * Wᴴᴴ = diagonal fun b => (lam b : ℂ) := by
    rw [conjTranspose_conjTranspose, hqW]
    simp only [Matrix.mul_assoc]
    rw [hW, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  -- the eigenvalues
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
  -- transport to the eigenbasis
  have hwave : conjU Wᴴ (wave L q (waveNumber L n)) = waveD lam (phase L n) := by
    rw [conjU_wave hWu, hdiag, wave_diagonal]
  have hY0 : ((s * diffusionConstant J r * kappa (waveNumber L n) ^ 2 : ℝ) : ℂ) • conjU Wᴴ Y
      - generator J r (conjU Wᴴ Y) = waveD lam (phase L n) := by
    rw [← hwave, ← hY, conjU_sub, conjU_smul, conjU_generator]
  obtain ⟨Δ, h1, h2, h3⟩ := diffusion_diagonal lam hlam hχ J r hr n hn hL s hs _ hY0
  refine ⟨Δ, ?_, h2, h3⟩
  rw [← h1, ← hwave, ip_conjU hWu]

/-- **Gaussian diffusion with `𝒟 = r + J²/r`: the resolvent identity** (thm:noise-diffusion). -/
theorem noiseDiffusion : NoiseDiffusion :=
  ⟨8, fun d L q hq hq0 hqt J r hr n hn hL s hs =>
    noise_diffusion_explicit d L q hq hq0 hqt J r hr n hn hL s hs⟩

/-- **The diffusive limit of the resolvent** (thm:noise-diffusion). -/
theorem noiseDiffusionLimit : NoiseDiffusionLimit := by
  intro J r hr ε hε
  set a : ℝ := J / r with ha
  have ha2 : 0 < 1 + a ^ 2 := by positivity
  have hK : 0 < 8 * a ^ 2 * (1 + a ^ 2) + 1 := by positivity
  refine ⟨ε / (8 * a ^ 2 * (1 + a ^ 2) + 1), by positivity, ?_⟩
  intro d L q hq hq0 hqt n hn hL hκ s hs Y hY
  obtain ⟨Δ, h1, h2, h3⟩ := (noise_diffusion_explicit d L q hq hq0 hqt J r hr n hn hL s hs).2 Y hY
  rw [h1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set κ : ℝ := kappa (waveNumber L n) with hκdef
  have hκ0 : 0 ≤ κ := norm_nonneg _
  have h4 : Δ ≤ a ^ 2 / (1 + a ^ 2) := h3.trans (min_le_left _ _)
  have h5 : Δ ≤ 8 * (1 + s) * a ^ 2 * κ := h3.trans (min_le_right _ _)
  have h6 : (1 + s) / (1 + a ^ 2) ≤ 1 + s - Δ := by
    have : (1 + s) / (1 + a ^ 2) = 1 + s - (a ^ 2 + s * a ^ 2) / (1 + a ^ 2) := by
      field_simp; ring
    rw [this]
    have : a ^ 2 / (1 + a ^ 2) ≤ (a ^ 2 + s * a ^ 2) / (1 + a ^ 2) :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) ha2.le
    linarith
  have h7 : 0 < (1 + s) / (1 + a ^ 2) := by positivity
  have h8 : 0 < 1 + s - Δ := lt_of_lt_of_le h7 h6
  have h9 : 1 / (1 + s - Δ) - 1 / (1 + s) = Δ / ((1 + s - Δ) * (1 + s)) := by
    field_simp; ring
  rw [h9, abs_of_nonneg (by positivity)]
  have h10 : Δ / ((1 + s - Δ) * (1 + s)) ≤ 8 * a ^ 2 * (1 + a ^ 2) * κ := by
    rw [div_le_iff₀ (by positivity)]
    have h11 : (1 + s) ≤ (1 + a ^ 2) * (1 + s - Δ) := by
      rw [div_le_iff₀ ha2] at h6; linarith
    have h12 : 0 ≤ 8 * a ^ 2 * κ * (1 + s) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h11 h12]
  refine lt_of_le_of_lt h10 ?_
  rw [lt_div_iff₀ hK] at hκ
  nlinarith [mul_nonneg hκ0 (sq_nonneg a)]

end Kpz.Noise
