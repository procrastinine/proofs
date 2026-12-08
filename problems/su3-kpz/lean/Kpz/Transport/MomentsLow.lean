import Kpz.Transport.MomentsTail
import Mathlib.Analysis.Convex.Integral

noncomputable section
open Filter Set MeasureTheory Real Matrix
open scoped Topology
namespace Kpz.Transport

theorem integrable_freqMoment_le_two {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2)
    (h : Integrable (fun ω : ℝ => ω^2) μ) : Integrable (fun ω : ℝ => |ω|^p) μ := by
  apply ((integrable_const (1:ℝ)).add h).mono' (by fun_prop)
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  change _ ≤ 1 + ω^2
  rcases le_total |ω| 1 with hl | hl
  · linarith [Real.rpow_le_one (abs_nonneg ω) hl hp, sq_nonneg ω]
  · have := Real.rpow_le_rpow_of_exponent_le hl hp'
    rw [Real.rpow_two, sq_abs] at this
    linarith

/-- thm:freq-moments(v), upper bounds for `p ≤ 4/3`, for every chain with constants `c`. -/
theorem freq_upper_critical (c : LaxChain.LConsts) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ, 0 < p → p ≤ 4/3 →
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (X : LaxChain.LChain c H),
    freqMoment (X.S k) p ≤ U * (Dk k)^(3*p/2)*exp (B*Phi (waveLog k)) := by
  obtain ⟨C,hC,T⟩ := LaxChain.endpoint_exp c
  let B := 2*C+1
  have hB : 0 ≤ B := by dsimp [B]; linarith
  refine ⟨B,hB,fun p hp hp' => ?_⟩
  let U := 1+6*C*exp (p+2/3)+c.ι*exp 4
  have hU : 0 < U := by dsimp [U]; have := c.ι_pos; positivity
  refine ⟨U,hU,?_⟩
  filter_upwards [eventually_Dk_pos, waveLog_tendsto.eventually_ge_atTop 2] with k hk hL
  intro H _ _ _ X
  let L := waveLog k
  let ℓ := 3/2*L
  let n := ⌊ℓ-1⌋₊
  have hL0 : 0 ≤ L := by change 2 ≤ L at hL; linarith
  have hℓ : 1 ≤ ℓ := by change 2 ≤ L at hL; dsimp [ℓ]; linarith
  have hn : (n:ℝ) ≤ ℓ-1 := Nat.floor_le (by linarith)
  have hn' : ℓ-1 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hΦ := Phi_nonneg L
  have hΦ' : Phi ℓ ≤ 2*Phi L := (Phi_mono (by linarith) (by dsimp [ℓ]; linarith)).trans (Phi_two_mul hL0)
  haveI := X.S_prob k
  have hi2 := LaxChain.integrable_sq_of_ward (X.I_univ k) (X.ward k)
  have hi := integrable_freqMoment_le_two hp.le (show p ≤ 2 by linarith) hi2
  have hD : (Dk k)^2 = exp (-2*L) := by rw [sq, Dk_eq_exp hk, ← exp_add]; congr 1; dsimp [L]; ring
  have hD' : (Dk k)^(3*p/2) = exp (-ℓ*p) := by rw [Dk_pow_exp hk]; congr 1; dsimp [ℓ,L]; ring
  have hDle : (Dk k)^2 ≤ exp (-ℓ*p) := by
    rw [hD, exp_le_exp]; dsimp [ℓ]; nlinarith [mul_nonneg (sub_nonneg.mpr hp') hL0]
  have hw : 1 ≤ exp (B*Phi L) := one_le_exp (mul_nonneg hB hΦ)
  let v := exp (-ℓ*p)*exp (B*Phi L)
  have hv : exp (-ℓ*p) ≤ v := le_mul_of_one_le_right (exp_pos _).le hw
  have hm : MeasurableSet {ω : ℝ | |ω| < exp (-ℓ)} := measurableSet_lt continuous_abs.measurable measurable_const
  have hlow : ∫ ω in {ω : ℝ | |ω| < exp (-ℓ)}, |ω|^p ∂X.S k ≤ v := by
    calc _ ≤ ∫ _ in {ω : ℝ | |ω| < exp (-ℓ)}, exp (-ℓ*p) ∂X.S k :=
           setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hm (fun ω hω => by
             rw [exp_mul]; exact Real.rpow_le_rpow (abs_nonneg _) hω.le hp.le)
      _ ≤ exp (-ℓ*p) := by rw [setIntegral_const,smul_eq_mul]; exact mul_le_of_le_one_left (exp_pos _).le measureReal_le_one
      _ ≤ v := hv
  have hb := integral_band_le (X.S k) hi ℓ n (fun j => exp ((j+1-ℓ)*p)) (fun j _ ω hω => by
    rw [exp_mul]; exact Real.rpow_le_rpow (abs_nonneg _) hω.2.le hp.le)
  have ht (j : ℕ) (hj : j ∈ Finset.range n) : exp ((j+1-ℓ)*p)*(X.S k (shell ℓ j)).toReal ≤
      C * exp (p+2/3) * exp (-ℓ*p + (2*C)*Phi L) := by
    have hj1 : (j:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
    have hi := LaxChain.I_shell_le X hC (T H X) k ℓ j (by linarith)
    have hs := LaxChain.S_shell_le X k ℓ j
    calc _ ≤ exp ((j+1-ℓ)*p) * ((Dk k)^2*(C*exp (-(2/3)*(ℓ-j-1)+C*Phi ℓ))*exp (2*(ℓ-j))) := by
            gcongr
            exact hs.trans (by gcongr)
      _ = C*exp (((j+1-ℓ)*p) + (-2*L) + (-(2/3)*(ℓ-j-1)+C*Phi ℓ) + 2*(ℓ-j)) := by
            rw [hD]; simp only [exp_add]; ring
      _ ≤ _ := by
        rw [mul_assoc, ← exp_add]
        apply mul_le_mul_of_nonneg_left _ hC
        apply exp_le_exp.mpr
        have hpterm := mul_nonneg (sub_nonneg.mpr hp') (Nat.cast_nonneg (α := ℝ) j)
        have := mul_le_mul_of_nonneg_left hΦ' hC
        dsimp only [ℓ] at *
        linarith
  have hnum : (n:ℝ) ≤ 6*exp (Phi L) := by
    have h1 := Phi_sq_ge hL0
    have h2 := Real.pow_div_factorial_le_exp (Phi L) hΦ 2
    norm_num at h2
    dsimp only [ℓ] at hn
    linarith
  have hband : ∫ ω in band ℓ n, |ω|^p ∂X.S k ≤ (6*C*exp (p+2/3))*v := by
    refine hb.trans ((Finset.sum_le_sum ht).trans ?_)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hcnt := mul_le_mul_of_nonneg_right hnum (show 0 ≤ C*exp (p+2/3)*exp (-ℓ*p+(2*C)*Phi L) by positivity)
    refine hcnt.trans_eq ?_
    dsimp only [v, B]
    rw [show (2*C+1)*Phi L = (2*C)*Phi L+Phi L by ring]
    simp only [exp_add]; ring
  let R := {ω : ℝ | exp (n-ℓ) ≤ |ω|}
  have hmR : MeasurableSet R := measurableSet_le measurable_const continuous_abs.measurable
  have hrest : ∫ ω in R, |ω|^p ∂X.S k ≤ (c.ι*exp 4)*v := by
    have hf (ω : ℝ) (hwR : ω ∈ R) : |ω|^p ≤ exp 4*ω^2 := by
      have hω : 0 < |ω| := (exp_pos _).trans_le hwR
      have hg : |ω|^(p-2) ≤ exp 4 := by
        calc _ ≤ (exp (n-ℓ))^(p-2) := Real.rpow_le_rpow_of_nonpos (exp_pos _) hwR (by linarith)
          _ ≤ exp 4 := by rw [← exp_mul,exp_le_exp]; nlinarith [mul_nonneg hp.le (show 0 ≤ ℓ-n by linarith), mul_nonneg (show 0 ≤ (n:ℝ)-ℓ+2 by linarith) (show 0 ≤ 2-p by linarith)]
      calc _ = |ω|^(p-2)*ω^2 := by rw [← sq_abs ω, ← Real.rpow_two, ← Real.rpow_add hω]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hg (sq_nonneg _)
    calc _ ≤ ∫ ω in R, exp 4*ω^2 ∂X.S k := setIntegral_mono_on hi.integrableOn (hi2.const_mul _).integrableOn hmR hf
      _ ≤ exp 4 * ((Dk k)^2*c.ι) := by
          rw [integral_const_mul,setIntegral_sq_of_ward (X.ward k) R hmR]
          gcongr
          exact LaxChain.I_toReal_le_iota X k R
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left (hDle.trans hv) (show 0 ≤ c.ι*exp 4 by have := c.ι_pos; positivity); linarith
  have hs := integral_add_compl hm hi
  have hh : {ω : ℝ | |ω| < exp (-ℓ)}ᶜ = {ω : ℝ | exp (-ℓ) ≤ |ω|} := by ext; simp
  rw [hh, upper_split ℓ n,setIntegral_union (disjoint_upper_split ℓ n) hmR hi.integrableOn hi.integrableOn] at hs
  change _ + (_ + ∫ ω in R, |ω|^p ∂X.S k) = freqMoment (X.S k) p at hs
  rw [hD',mul_assoc]
  change _ ≤ U*v
  dsimp only [U]
  linarith
end Kpz.Transport
