import Kpz.Main
import Kpz.Transport.ConstantLevel

/-! Constant-level times occur inside every sufficiently late subpolynomial window. -/
noncomputable section
open Real MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

namespace Kpz.Transport

private lemma integrated_split {F : ℝ → ℝ} {τ T b a : ℝ} (hτ : 0 < τ) (hT : τ ≤ T)
    (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h₀ : ∀ t ∈ Ioc 0 T, 0 ≤ F t)
    (h₁ : ∀ t ∈ Ioc 0 τ, F t ≤ b * t ^ ((4:ℝ)/3))
    (h₂ : ∀ t ∈ Icc τ T, F t ≤ a * t ^ ((4:ℝ)/3)) :
    ∫ t in Ioc 0 T, F t / t^2 ≤ 3*b*τ ^ ((1:ℝ)/3) + 3*a*T ^ ((1:ℝ)/3) := by
  let p := (-2:ℝ)/3
  have hint (s : ℝ) : IntegrableOn (fun t : ℝ => t ^ p) (Ioc 0 s) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) (by dsimp [p]; norm_num)).1
  have integral (s : ℝ) (hs : 0 ≤ s) : ∫ t in Ioc 0 s, t ^ p = 3*s ^ ((1:ℝ)/3) := by
    rw [← intervalIntegral.integral_of_le hs, integral_rpow (Or.inl (by dsimp [p]; norm_num))]
    norm_num [p, show ((-2:ℝ)/3 + 1) = 1/3 by norm_num] <;> ring
  let f := (Ioc 0 τ).indicator (fun t : ℝ => b*t^p)
  have hf : IntegrableOn f (Ioc 0 T) volume := ((hint T).const_mul b).indicator measurableSet_Ioc
  have hI : ∫ t in Ioc 0 T, f t = 3*b*τ ^ ((1:ℝ)/3) := by
    dsimp only [f]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_right hT),
      integral_const_mul, integral τ hτ.le]
    ring
  have reduce (c t : ℝ) (ht : 0 < t) (h : F t ≤ c*t^((4:ℝ)/3)) : F t / t^2 ≤ c*t^p := by
    calc _ ≤ (c*t^((4:ℝ)/3))/t^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
      _ = _ := by rw [mul_div_assoc, show p = (4:ℝ)/3 - (2:ℕ) by dsimp [p]; norm_num,
                        Real.rpow_sub ht, Real.rpow_natCast]
  calc _ ≤ ∫ t in Ioc 0 T, f t + a*t^p := by
         apply integral_mono_of_nonneg _ (hf.add ((hint T).const_mul a)) _
         · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
           exact div_nonneg (h₀ _ ht) (sq_nonneg _)
         · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
           change F t / t ^ 2 ≤ f t + a*t^p
           by_cases hc : t ≤ τ
           · have h := reduce b t ht.1 (h₁ t ⟨ht.1,hc⟩)
             rw [show f t = _ from indicator_of_mem (s := Ioc 0 τ) ⟨ht.1,hc⟩ _]
             exact h.trans (le_add_of_nonneg_right (mul_nonneg ha (Real.rpow_nonneg ht.1.le _)))
           · rw [show f t = _ from indicator_of_notMem (s := Ioc 0 τ) (fun h => hc h.2) _, zero_add]
             exact reduce a t ht.1 (h₂ t ⟨le_of_not_ge hc,ht.2⟩)
    _ = _ := by rw [integral_add hf ((hint T).const_mul a), hI, integral_const_mul, integral _ (hτ.le.trans hT)]; ring

end Kpz.Transport

namespace Kpz.Main

open Kpz.Setting Kpz.ZeroMomentum
open Kpz.Transport
variable {d : ℕ} [NeZero d]

/-- The explicit prefactor of the time window follows for the same constant C
that bounds the second moment above. -/
theorem explicit_window_of_average (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {C b T₀ : ℝ}
    (hC₁ : 1 ≤ C) (hb : 0 < b) (hb' : b ≤ C)
    (upper : ∀ s, exp 1 ≤ s → (∑' x : ℤ, (x:ℝ)^2 * ct q s x) ≤
      2*C*s^((4:ℝ)/3)*exp (C*Phi (log s)))
    (lower : ∀ T ≥ T₀, b*T^((1:ℝ)/3) ≤ ∫ s in Ioc 0 T,
      (∑' x : ℤ, (x:ℝ)^2 * ct q s x)/s^2)
    {τ : ℝ} (hτ₀ : max (exp 1) T₀ ≤ τ) :
    ∃ t ∈ Icc τ (τ*(36*C/b)^3*exp (3*C*Phi (log τ))),
      b/6*t^((4:ℝ)/3) ≤ ∑' x : ℤ, (x:ℝ)^2*ct q t x := by
  obtain ⟨c, _, hm⟩ := exists_concrete_chainZero hd
  obtain ⟨X, _, _, hct⟩ := hm q hqH hq0 hq
  have hτ := (le_max_left (exp 1) T₀).trans hτ₀
  have hC : 0 ≤ C := zero_le_one.trans hC₁
  let a := b/6
  have ha : 0 < a := by dsimp [a]; positivity
  let B := max (2*C) (2*exp 1)
  have hB : 0 < B := (by positivity : 0 < 2*exp 1).trans_le (le_max_right _ _)
  let k := 36*C/b
  have hk : 1 ≤ k := (one_le_div hb).2 (by linarith)
  let E := exp (C*Phi (log τ))
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hC (Phi_nonneg _))
  have hτ0 := (exp_pos 1).trans_le hτ
  let T := τ * (k*E)^3
  have hT : τ ≤ T := le_mul_of_one_le_right hτ0.le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hk hE))
  have hTc : T ^ ((1:ℝ)/3) = τ ^ ((1:ℝ)/3) * (k*E) := by
    dsimp only [T]
    rw [Real.mul_rpow hτ0.le (by positivity), ← Real.rpow_natCast_mul (by positivity : 0 ≤ k*E)]
    norm_num
  have hTe : T = τ*k^3*exp (3*C*Phi (log τ)) := by
    dsimp [T,E]
    rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
    congr 1 <;> ring_nf
  rw [← hTe]
  by_contra! h
  have hpos (t : ℝ) (ht : 0 < t) : 0 ≤ X2 X.toChain t := by
    rw [show X2 X.toChain t = _ from X.X2_formula t ht.le]
    exact integral_nonneg (kernT_nonneg _)
  have hprior (t : ℝ) (ht : t ∈ Ioc 0 τ) : X2 X.toChain t ≤ (B*E)*t^((4:ℝ)/3) := by
    by_cases hc : exp 1 ≤ t
    · have H : X2 X.toChain t ≤ 2*C*t^((4:ℝ)/3)*exp (C*Phi (log t)) := by simpa only [X2,hct] using upper t hc
      have hphi := Phi_mono (Real.log_nonneg ((Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hc))
                              (Real.log_le_log ht.1 ht.2)
      have hfactor := mul_le_mul (le_max_left (2*C) (2*exp 1))
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hphi hC)) (exp_pos _).le hB.le
      calc _ ≤ _ := H
        _ = (2*C*exp (C*Phi (log t))) * t^((4:ℝ)/3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg ht.1.le _)
    · have hr := (div_le_iff₀ (sq_pos_of_pos ht.1)).mp (X2_rate_range X ht.1).2
      have hsm : t ^ ((2:ℝ)/3) ≤ exp 1 := by
        calc _ ≤ (exp 1) ^ ((2:ℝ)/3) := Real.rpow_le_rpow ht.1.le (le_of_not_ge hc) (by norm_num)
          _ ≤ (exp 1) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by norm_num)) (by norm_num)
          _ = _ := Real.rpow_one _
      have hsplit : t^2 = t^((2:ℝ)/3) * t^((4:ℝ)/3) := by
        rw [← Real.rpow_add ht.1]; norm_num
      rw [hsplit] at hr
      have hfac : 2*t^((2:ℝ)/3) ≤ B*E := (mul_le_mul_of_nonneg_left hsm (by norm_num)).trans
        ((le_max_right _ _).trans (le_mul_of_one_le_right hB.le hE))
      exact hr.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg ht.1.le _))
  have hsmall (t : ℝ) (ht : t ∈ Icc τ T) : X2 X.toChain t ≤ a*t^((4:ℝ)/3) := by
    simpa only [X2, hct, a] using (h t ht).le
  have hu := integrated_split (F := X2 X.toChain) hτ0 hT (mul_nonneg hB.le (by positivity)) ha.le
    (fun t ht => hpos t ht.1) hprior hsmall
  have hl := lower T (((le_max_right _ _).trans hτ₀).trans hT)
  have hl' : b*T^((1:ℝ)/3) ≤ ∫ t in Ioc 0 T, X2 X.toChain t / t^2 := by simpa only [X2, hct] using hl
  have H := hl'.trans hu
  rw [hTc] at H
  have he : b = 6*a := by dsimp [a]; ring
  rw [he] at H
  have hdelta : B < a*k := by
    have em : exp 1 < 3 := Real.exp_one_lt_three
    have hm : B < 6*C := max_lt (by linarith) (by linarith)
    have hk' : a*k = 6*C := by dsimp [a,k]; field_simp; ring
    rwa [hk']
  nlinarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hdelta (lt_of_lt_of_le zero_lt_one hE))
             (Real.rpow_pos_of_pos hτ0 ((1:ℝ)/3))]

/-- t2:prop:windows(ii). Every late interval with a subpolynomial
multiplicative width contains a time of constant-level three-halves transport. -/
theorem second_moment_window_of_average (hd : 2 ≤ d) {b T₀ : ℝ} (hb : 0 < b)
    (lower : ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ T ≥ T₀,
      b*T^((1:ℝ)/3) ≤ ∫ t in Ioc 0 T, (∑' x : ℤ, (x:ℝ)^2*ct q t x)/t^2) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 ≤ C ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    ∀ τ : ℝ, max (exp 1) T₀ ≤ τ → ∃ t ∈ Icc τ (τ*K*exp (3*C*Phi (log τ))),
      (b/6) * t^((4:ℝ)/3) ≤ ∑' x : ℤ, (x:ℝ)^2 * ct q t x := by
  obtain ⟨A,hA,H⟩ := second_moment hd
  let C := max 1 (max b A)
  have hC : 1 ≤ C := le_max_left _ _
  have hbC : b ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hAC : A ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hk : 1 ≤ 36*C/b := (one_le_div hb).mpr (by linarith)
  refine ⟨(36*C/b)^3,C,one_le_pow₀ hk,zero_le_one.trans hC,?_⟩
  intro q hH h0 ht τ hτ
  apply explicit_window_of_average hd hH h0 ht hC hb hbC _ (lower q hH h0 ht) hτ
  intro t hte
  have ht0 := (exp_pos 1).trans_le hte
  apply (H q hH h0 ht t hte).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : A ≤ 2*C) (Real.rpow_nonneg ht0.le _))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAC (Phi_nonneg _))) (exp_pos _).le (by positivity)

theorem second_moment_time_window (hd : 2 ≤ d) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 ≤ C ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    ∀ τ : ℝ, exp 1 ≤ τ → ∃ t ∈ Icc τ (τ*K*exp (3*C*Phi (log τ))),
      11/72*csharp d * t^((4:ℝ)/3) ≤ ∑' x : ℤ, (x:ℝ)^2 * ct q t x := by
  have hc : 0 < 11/12*csharp d := by positivity [csharp_pos d]
  have H := second_moment_window_of_average hd hc
    (fun _ hH h0 ht _ hT => second_moment_time_average hd hH h0 ht hT)
  simpa only [max_eq_left (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)),
    show 11/12*csharp d/6 = 11/72*csharp d by ring] using H

end Kpz.Main
