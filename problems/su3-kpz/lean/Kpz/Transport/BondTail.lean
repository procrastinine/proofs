import Kpz.Transport.BondMeasure
noncomputable section
open Filter Set Real MeasureTheory Matrix
open scoped Topology ENNReal
namespace Kpz.Transport

open Kpz.Setting Kpz.ZeroMomentum

theorem bond_growth_log (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ l U B T : ℝ, 0 < l ∧ 0 < U ∧ 0 ≤ B ∧ 0 ≤ T ∧
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ τ : ℝ, T ≤ τ →
      l*exp ((2/3)*τ-B*Phi τ) ≤ bondVariance q (exp τ) ∧
      bondVariance q (exp τ) ≤ U*exp ((2/3)*τ+B*Phi τ) := by
  obtain ⟨B,hB,H⟩ := Main.spatial_moments hd
  obtain ⟨l,U,t₀,hl,hlu,h⟩ := H 1 (by norm_num) (by norm_num)
  refine ⟨l,U,B,max 0 t₀,hl,hl.trans_le hlu,hB,le_max_left _ _, fun q hqH hq0 hq τ hτ => ?_⟩
  have htime : t₀ ≤ exp τ := by linarith [Real.add_one_le_exp τ,(le_max_right _ _).trans hτ]
  have hh := h q hqH hq0 hq (exp τ) htime
  simp only [log_exp,mul_one,Real.rpow_one,← exp_mul,mul_assoc,← exp_add] at hh
  simpa only [bondVariance,sub_eq_add_neg,neg_mul,mul_comm (2/3:ℝ) τ] using hh

theorem local_small_upper {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ U B : ℝ, 0 < U ∧ 0 ≤ B ∧ ∀ (q : Matrix (Fin d) (Fin d) ℂ) (hqH : qᴴ=q) (hq0 : q ≠ 0) (hq : trace q = 0)
      (L : ℝ), 0 ≤ L → ((localCurrent hqH hq0 hq) (Icc (-exp (-L)) (exp (-L)))).toReal ≤ U*exp (-(4/3)*L+B*Phi L) := by
  obtain ⟨l,U,B,T,hl,hU,hB,hT,H⟩ := bond_growth_log d hd
  let V := max (2*U) (2*exp ((4/3)*T))
  have hV : 0 < V := (mul_pos (by norm_num) hU).trans_le (le_max_left _ _)
  refine ⟨V,B,hV,hB,fun q hqH hq0 hq L hL => ?_⟩
  let μ := localCurrent hqH hq0 hq
  let S := Icc (-exp (-L)) (exp (-L))
  have hΦ := mul_nonneg hB (Phi_nonneg L)
  by_cases ht : T ≤ L
  · have hscale (ω : ℝ) (hw : ω ∈ S) : |ω*exp L| ≤ 1 := by
      rw [abs_mul,abs_of_pos (exp_pos _)]
      have hh := mul_le_mul_of_nonneg_right (abs_le.mpr hw) (exp_pos L).le
      simpa [← exp_add] using hh
    have hi := local_kernel_integrable hqH hq0 hq (exp L)
    have hh : μ.real S*(43/48*(exp L)^2) ≤ U*exp ((2/3)*L+B*Phi L) := by
      calc _ = ∫ _ in S, 43/48*(exp L)^2 ∂μ := by rw [setIntegral_const,smul_eq_mul]
        _ ≤ ∫ ω in S, kernT (exp L) ω ∂μ := setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn measurableSet_Icc
          (fun ω hw => kernT_ge (hscale ω hw))
        _ ≤ ∫ ω, kernT (exp L) ω ∂μ := setIntegral_le_integral hi (ae_of_all _ (kernT_nonneg _))
        _ = bondVariance q (exp L) := (cut_kernel_formula hd hqH hq0 hq _).1.trans (cut_kernel_formula hd hqH hq0 hq _).2
        _ ≤ _ := (H q hqH hq0 hq L ht).2
    change μ.real S ≤ _
    apply le_of_mul_le_mul_right _ (show 0 < (43/48:ℝ)*(exp L)^2 by positivity)
    refine hh.trans ?_
    have he : exp (-(4/3)*L+B*Phi L)*(exp L)^2 = exp ((2/3)*L+B*Phi L) := by
      rw [sq,← exp_add,← exp_add]; congr 1; ring
    have hv' : U ≤ V*(43/48) := by have := (le_max_left (2*U) (2*exp ((4/3)*T))); change 2*U ≤ V at this; linarith
    have hh' := mul_le_mul_of_nonneg_right hv' (exp_pos ((2/3)*L+B*Phi L)).le
    rw [← he] at hh' ⊢
    linarith
  · have hm : μ.real S ≤ 2 := by
      have hh := measureReal_mono (μ := μ) (subset_univ S)
      change μ.real S ≤ (μ univ).toReal at hh
      simpa only [μ,localCurrent_univ,ENNReal.toReal_ofNat] using hh
    change μ.real S ≤ _
    apply hm.trans
    have hpos : 1 ≤ exp ((4/3)*T + (-(4/3)*L+B*Phi L)) := one_le_exp (by linarith)
    have hu' := mul_le_mul_of_nonneg_right (le_max_right (2*U) (2*exp ((4/3)*T))) (exp_pos (-(4/3)*L+B*Phi L)).le
    rw [exp_add] at hpos
    dsimp [V]; linarith

theorem kernT_bound_away (t : ℝ) {a ω : ℝ} (ha : 0 < a) (hw : a ≤ |ω|) :
    kernT t ω ≤ 4/a^2 := by
  have hp := ha.trans_le hw
  rw [kernT,if_neg (abs_pos.mp hp)]
  calc 2*(1-cos (ω*t))/ω^2 ≤ 4/ω^2 := by gcongr; linarith [neg_one_le_cos (ω*t)]
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ha) (by rw [← sq_abs ω]; exact pow_le_pow_left₀ ha.le hw 2)

theorem local_tail_kernel {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ V B : ℝ, 0 < V ∧ 0 ≤ B ∧ ∀ (q : Matrix (Fin d) (Fin d) ℂ) (hqH : qᴴ=q) (hq0 : q ≠ 0) (hq : trace q = 0)
      (L t : ℝ), 0 ≤ L → (∫ ω in {ω : ℝ | exp (-L) ≤ |ω|}, kernT t ω ∂localCurrent hqH hq0 hq) ≤ V*exp ((2/3)*L+B*Phi L) := by
  obtain ⟨U,B,hU,hB,H⟩ := local_small_upper hd
  let V := 16*U*exp (4/3)+8*exp 2
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨V,B+1,hV,by linarith,fun q hqH hq0 hq L t hL => ?_⟩
  let μ := localCurrent hqH hq0 hq
  let n := ⌊L⌋₊
  have hn : (n:ℝ) ≤ L := Nat.floor_le hL
  have hn' : L < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hΦ := Phi_nonneg L
  have heB : 1 ≤ exp ((2/3)*L + (B+1)*Phi L) := one_le_exp (by nlinarith [mul_nonneg hB hΦ])
  have hpow (j : ℕ) : 4/exp (j-L)^2 = 4*exp (2*(L-j)) := by
    rw [div_eq_mul_inv,sq,← exp_add,← exp_neg]; congr 2; ring
  have hi := local_kernel_integrable hqH hq0 hq t
  have hband := integral_band_le μ hi L n (fun j => 4*exp (2*(L-j))) (fun j _ ω hw =>
    (kernT_bound_away t (exp_pos _) hw.1).trans_eq (hpow j))
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) : 4*exp (2*(L-j))*μ.real (shell L j) ≤
      4*U*exp ((2/3)*L+4/3+B*Phi L) := by
    have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
    let L' := L-j-1
    have hL' : 0 ≤ L' := by dsimp [L']; linarith
    have hp' := Phi_mono hL' (show L' ≤ L by dsimp [L']; linarith [Nat.cast_nonneg (α := ℝ) j])
    have hsub : shell L j ⊆ Icc (-exp (-L')) (exp (-L')) := by
      intro ω hw
      apply abs_le.mp
      have hh := hw.2.le
      dsimp only [L']; convert hh using 2 <;> ring
    have hm := (measureReal_mono (μ := μ) hsub).trans (H q hqH hq0 hq L' hL')
    calc _ ≤ 4*exp (2*(L-j))*(U*exp (-(4/3)*L'+B*Phi L')) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 4*U*exp (2*(L-j)+(-(4/3)*L'+B*Phi L')) := by simp only [exp_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); apply exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hp' hB
        dsimp only [L'] at *; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hnum : (n:ℝ) ≤ 4*exp (Phi L) := by
    have h1 := Phi_sq_ge hL
    have h2 := Real.pow_div_factorial_le_exp (Phi L) hΦ 2; norm_num at h2; linarith
  have hb : (∫ ω in band L n, kernT t ω ∂μ) ≤ 16*U*exp (4/3)*exp ((2/3)*L+(B+1)*Phi L) := by
    refine hband.trans ((Finset.sum_le_sum hterm).trans ?_)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hh := mul_le_mul_of_nonneg_right hnum (show 0 ≤ 4*U*exp ((2/3)*L+4/3+B*Phi L) by positivity)
    refine hh.trans_eq ?_
    rw [show (B+1)*Phi L=B*Phi L+Phi L by ring]
    simp only [exp_add]; ring
  let R := {ω : ℝ | exp (n-L) ≤ |ω|}
  have hmR : MeasurableSet R := measurableSet_le measurable_const continuous_abs.measurable
  have hrest : (∫ ω in R, kernT t ω ∂μ) ≤ 8*exp 2 := by
    have hf (ω : ℝ) (hw : ω ∈ R) := (kernT_bound_away t (exp_pos _) hw).trans_eq (hpow n)
    have hu' : μ.real R ≤ 2 := by
      have hu := measureReal_mono (μ := μ) (subset_univ R)
      change μ.real R ≤ (μ univ).toReal at hu
      simpa [μ, localCurrent_univ] using hu
    calc _ ≤ ∫ _ in R, 4*exp (2*(L-n)) ∂μ := setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hmR hf
      _ ≤ 2*(4*exp 2) := by
        rw [setIntegral_const,smul_eq_mul]
        gcongr; linarith
      _ = _ := by ring
  rw [upper_split L n,setIntegral_union (disjoint_upper_split L n) hmR hi.integrableOn hi.integrableOn]
  dsimp only [V]; change _ + (∫ ω in R, kernT t ω ∂μ) ≤ _
  have := le_mul_of_one_le_right (show 0 ≤ 8*exp 2 by positivity) heB
  linarith
end Kpz.Transport
