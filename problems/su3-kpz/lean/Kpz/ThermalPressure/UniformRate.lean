import Kpz.ThermalPressure.UniformMean

/-!
# The rate of the uniform estimate

A scale `y`, which is a small power of `N`, separates the small momenta `|p| ≤ y` from the large
ones. For small momenta the errors of the Fejér mean, of the coefficients and of the lattice sum are
powers of `y`. For large momenta the function of the site and its limit are both of the order `1/p²`.
-/

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology

namespace Kpz.ThermalPressure.Fejer
open Kpz.Fibre Kpz.Transport Kpz.ThermalTransport

/-- The order of the Fejér mean. -/
lemma order_exists {N y : ℝ} {Q : ℕ} (hN : 1 ≤ N) (hy : 1 ≤ y) :
    ∃ L : ℕ, 0 < L ∧ N^2*y^(Q+2) ≤ L ∧ (L:ℝ) ≤ 2*(N^2*y^(Q+2)) := by
  have h₁ : 1 ≤ N^2*y^(Q+2) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) (one_le_pow₀ hy)
  refine ⟨⌈N^2*y^(Q+2)⌉₊,Nat.ceil_pos.mpr (by linarith),Nat.le_ceil _,?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ N^2*y^(Q+2))]

/-- The error of the Fejér mean. -/
lemma mean_rate {χ K N y : ℝ} {Q L : ℕ} (hχ : 0 ≤ χ) (hK : 0 ≤ K) (hN : 1 ≤ N) (hy : 1 ≤ y)
    (hyN : y^(Q+2) ≤ N) (hlog : (1+log N)^14 ≤ y) (hL₁ : N^2*y^(Q+2) ≤ L)
    (hL₂ : (L:ℝ) ≤ 2*(N^2*y^(Q+2))) :
    χ/(2*N^4)*(2*(K*(N^4/y)) + K*(N^6*y^Q)*(2*π*log (1+π*L)/L)) ≤ χ*K*(1+4*π)*(1/y) := by
  have hN₀ : 0 < N := by linarith
  have hy₀ : 0 < y := by linarith
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  have hL₀ : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hL₁
  have hlN : 0 ≤ log N := log_nonneg hN
  have h₁ : log (1+π*L) ≤ 4*y := by
    have h₂ : 1+π*L ≤ 8*N^3 := by
      have h₃ : (L:ℝ) ≤ 2*N^3 := by
        calc _ ≤ 2*(N^2*y^(Q+2)) := hL₂
          _ ≤ 2*(N^2*N) := by gcongr
          _ = _ := by ring
      have h₄ : 1 ≤ N^3 := one_le_pow₀ hN
      have h₅ : π*L ≤ 3.15*(2*N^3) := mul_le_mul hπ'.le h₃ hL₀.le (by norm_num)
      linarith
    have h₃ := log_le_log (by positivity) h₂
    rw [log_mul (by norm_num) (by positivity),log_pow,show (8:ℝ) = 2^3 by norm_num,log_pow] at h₃
    have h₄ := log_two_lt_d9
    have h₅ : 1+log N ≤ y := (le_self_pow₀ (by linarith) (by norm_num)).trans hlog
    push_cast at h₃
    linarith
  have h₂ : log (1+π*L)/L ≤ 4*y/(N^2*y^(Q+2)) :=
    div_le_div₀ (by positivity) h₁ (by positivity) hL₁
  calc _ = χ/(2*N^4)*(2*(K*(N^4/y)) + K*(N^6*y^Q)*(2*π*(log (1+π*L)/L))) := by
        rw [mul_div_assoc]
    _ ≤ χ/(2*N^4)*(2*(K*(N^4/y)) + K*(N^6*y^Q)*(2*π*(4*y/(N^2*y^(Q+2))))) := by gcongr
    _ = _ := by field_simp; ring

/-- The error of the coefficients. -/
lemma coefficient_rate {K N y e w : ℝ} {Q L a m : ℕ} (hm : 1 ≤ m) (hK : 0 ≤ K) (hN : 1 ≤ N)
    (hy : 1 ≤ y) (he : 0 ≤ e) (hL₂ : (L:ℝ) ≤ 2*(N^2*y^(Q+2))) (hw : y^((Q+3)*(a+1))*e ≤ w) :
    L/N^2*(2*(K*(2+L*(m/N^2))^a*e)) ≤ 4*K*(4*m)^a*w := by
  have hN₀ : 0 < N := by linarith
  have hy₀ : 0 < y := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨z,hz⟩ : ∃ z, z = y^(Q+2) := ⟨_,rfl⟩
  have hz₁ : 1 ≤ z := by rw [hz]; exact one_le_pow₀ hy
  rw [← hz] at hL₂
  have h₁ : L/N^2 ≤ 2*z := by rw [div_le_iff₀ (by positivity)]; linarith
  have h₂ : 2+L*(m/N^2) ≤ 4*m*z := by
    have h₃ : L*(m/N^2) ≤ 2*z*m := by
      calc _ = L/N^2*m := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
    have h₄ : 1 ≤ m*z := one_le_mul_of_one_le_of_one_le hm' hz₁
    linarith
  have h₃ : z^(a+1) ≤ y^((Q+3)*(a+1)) := by
    rw [hz,← pow_mul]
    exact pow_le_pow_right₀ hy (Nat.mul_le_mul_right _ (by omega))
  calc _ ≤ 2*z*(2*(K*(4*m*z)^a*e)) := by gcongr
    _ = 4*K*(4*m)^a*(z^(a+1)*e) := by rw [mul_pow]; ring
    _ ≤ 4*K*(4*m)^a*(y^((Q+3)*(a+1))*e) := by gcongr
    _ ≤ _ := by gcongr

/-- The error of the lattice sum. -/
lemma lattice_rate {B H M N y w p : ℝ} {Q L m : ℕ} (hm : 1 ≤ m) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hM : 0 ≤ M) (hN : 1 ≤ N) (hy : 1 ≤ y) (hp : |p| ≤ y) (hL₁ : N^2*y^(Q+2) ≤ L)
    (hL₂ : (L:ℝ) ≤ 2*(N^2*y^(Q+2))) (hw₁ : y^(Q+3)/N ≤ w) (hw₂ : (y^2)^(-(1/16):ℝ) ≤ w) :
    m/N^2*B + 2*(L*(m/N^2))*(H*sqrt (m/N^2) + |p| *(m/N^2)*B + m/N^2*B/(L*(m/N^2))) +
      2*((L*(m/N^2))^(-(1/16):ℝ)*M) ≤ (3*m*B + 4*m^2*H + 4*m^2*B + 2*M)*w := by
  have hN₀ : 0 < N := by linarith
  have hy₀ : 0 < y := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hL₀ : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hL₁
  obtain ⟨z,hz⟩ : ∃ z, z = y^(Q+2) := ⟨_,rfl⟩
  have hz₁ : 1 ≤ z := by rw [hz]; exact one_le_pow₀ hy
  have hzy : z*y/N ≤ w := by rw [hz,← pow_succ]; exact hw₁
  have hzy₁ : 1 ≤ z*y := one_le_mul_of_one_le_of_one_le hz₁ hy
  rw [← hz] at hL₁ hL₂
  obtain ⟨h,hh⟩ : ∃ h, h = (m:ℝ)/N^2 := ⟨_,rfl⟩
  have hh₀ : 0 < h := by rw [hh]; positivity
  have hhN : h ≤ m/N := by
    rw [hh]
    exact div_le_div_of_nonneg_left (by positivity) hN₀ (le_self_pow₀ hN two_ne_zero)
  have hsN : sqrt h ≤ m/N := by
    rw [hh,sqrt_div (by positivity),sqrt_sq hN₀.le]
    exact div_le_div_of_nonneg_right (sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hm' two_ne_zero⟩)
      hN₀.le
  obtain ⟨Λ,hΛ⟩ : ∃ Λ, Λ = L*h := ⟨_,rfl⟩
  have hΛ₀ : 0 < Λ := by rw [hΛ]; positivity
  have hΛ₂ : Λ ≤ 2*m*z := by
    calc _ ≤ 2*(N^2*z)*h := by rw [hΛ]; exact mul_le_mul_of_nonneg_right hL₂ hh₀.le
      _ = _ := by rw [hh]; field_simp
  have hΛ₁ : y^2 ≤ Λ := by
    calc y^2 ≤ z := by rw [hz]; exact pow_le_pow_right₀ hy (by omega)
      _ ≤ m*z := le_mul_of_one_le_left (by linarith) hm'
      _ = N^2*z*h := by rw [hh]; field_simp
      _ ≤ _ := by rw [hΛ]; exact mul_le_mul_of_nonneg_right hL₁ hh₀.le
  have h₁ : Λ^(-(1/16):ℝ) ≤ w :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) hΛ₁ (by norm_num)).trans hw₂
  have hw₀ : 0 ≤ w := le_trans (by positivity) hzy
  have h₂ : 1/N ≤ w := (div_le_div_of_nonneg_right hzy₁ hN₀.le).trans hzy
  have h₃ : h*B ≤ m*B*w := by
    calc _ ≤ m/N*B := mul_le_mul_of_nonneg_right hhN hB
      _ = m*B*(1/N) := by ring
      _ ≤ _ := by gcongr
  have h₄ : z/N ≤ w :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by linarith) hy) hN₀.le).trans hzy
  have h₅ : 2*Λ*(H*sqrt h) ≤ 4*m^2*H*w := by
    calc _ ≤ 2*(2*m*z)*(H*(m/N)) := by gcongr
      _ = 4*m^2*H*(z/N) := by ring
      _ ≤ _ := by gcongr
  have h₆ : 2*Λ*(|p| *h*B) ≤ 4*m^2*B*w := by
    calc _ ≤ 2*(2*m*z)*(y*(m/N)*B) := by gcongr
      _ = 4*m^2*B*(z*y/N) := by ring
      _ ≤ _ := by gcongr
  have h₇ : 2*Λ*(h*B/Λ) = 2*(h*B) := by field_simp
  have h₈ : 2*(Λ^(-(1/16):ℝ)*M) ≤ 2*M*w := by
    calc _ ≤ 2*(w*M) := by gcongr
      _ = _ := by ring
  rw [← hh,← hΛ,mul_add,mul_add,h₇]
  linarith [show (3*m*B + 4*m^2*H + 4*m^2*B + 2*M)*w =
    3*(m*B*w) + 4*m^2*H*w + 4*m^2*B*w + 2*M*w by ring]

/-- The scale `y` as a power of `N`, and the common rate of all errors. -/
lemma scale_power {δ y₀ : ℝ} (hδ : 0 < δ) (Q R m : ℕ) (hR : Q+3 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℝ in atTop, ∃ y : ℝ, y₀ ≤ y ∧ 1 ≤ y ∧ 1 ≤ N ∧ (m:ℝ) ≤ N ∧
      y^(Q+2) ≤ N ∧ (1+log N)^14 ≤ y ∧ 1/y ≤ N^(-η) ∧ y^R*N^(-δ) ≤ N^(-η) ∧
      y^(Q+3)/N ≤ N^(-η) ∧ (y^2)^(-(1/16):ℝ) ≤ N^(-η) := by
  obtain ⟨δ₀,hδ₀⟩ : ∃ δ₀, δ₀ = min δ 1 := ⟨_,rfl⟩
  have hδ₁ : 0 < δ₀ := by rw [hδ₀]; exact lt_min hδ one_pos
  have hδ₂ : δ₀ ≤ δ := by rw [hδ₀]; exact min_le_left _ _
  have hδ₃ : δ₀ ≤ 1 := by rw [hδ₀]; exact min_le_right _ _
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = δ₀/(R+1) := ⟨_,rfl⟩
  have hσ₀ : 0 < σ := by rw [hσ]; positivity
  have hσR : σ*(R+1) = δ₀ := by rw [hσ]; field_simp
  have hR' : (Q:ℝ)+3 ≤ R := by exact_mod_cast hR
  have hQσ : σ*(Q+3) ≤ σ*R := mul_le_mul_of_nonneg_left hR' hσ₀.le
  refine ⟨σ/8,by positivity,?_⟩
  have hlim : Tendsto (fun N : ℝ => N^σ) atTop atTop := tendsto_rpow_atTop hσ₀
  have hlog : ∀ᶠ N : ℝ in atTop, (1+log N)^14 ≤ N^σ := by
    have h₁ := (isLittleO_log_rpow_atTop (by positivity : 0 < σ/14)).bound
      (by norm_num : (0:ℝ) < 1/2)
    have h₂ := (tendsto_rpow_atTop (by positivity : 0 < σ/14)).eventually_ge_atTop 2
    filter_upwards [h₁,h₂,eventually_ge_atTop 1] with N h₁ h₂ hN
    have hl := log_nonneg hN
    rw [norm_of_nonneg hl,norm_of_nonneg (by positivity)] at h₁
    calc _ ≤ (N^(σ/14))^14 := pow_le_pow_left₀ (by linarith) (by linarith) 14
      _ = _ := by rw [← Real.rpow_mul_natCast (by linarith)]; congr 1; push_cast; ring
  filter_upwards [hlog,hlim.eventually_ge_atTop y₀,eventually_ge_atTop 1,
    eventually_ge_atTop (m:ℝ)] with N hl hy hN hmN
  have hN₀ : 0 < N := by linarith
  have hpow (j : ℕ) : (N^σ)^j = N^(σ*j) := (Real.rpow_mul_natCast hN₀.le _ _).symm
  have hle {a b : ℝ} (h : a ≤ b) : N^a ≤ N^b := Real.rpow_le_rpow_of_exponent_le hN h
  refine ⟨N^σ,hy,Real.one_le_rpow hN hσ₀.le,hN,hmN,?_,hl,?_,?_,?_,?_⟩
  · rw [hpow]
    calc _ ≤ N^(1:ℝ) := hle (by push_cast; linarith)
      _ = _ := Real.rpow_one N
  · rw [one_div,← Real.rpow_neg hN₀.le]
    exact hle (by linarith)
  · rw [hpow,← Real.rpow_add hN₀]
    exact hle (by linarith)
  · rw [hpow,div_eq_mul_inv,← Real.rpow_neg_one,← Real.rpow_add hN₀]
    exact hle (by push_cast; linarith)
  · rw [hpow,← Real.rpow_mul hN₀.le]
    exact hle (by push_cast; linarith)

/-- **The uniform estimate** for a function `W` of the momentum of a site, from the regularity of the
corresponding function `V` of a cell and the limits of its Fourier coefficients. The sine
coefficients have the limit zero. -/
theorem uniform_estimate {m : ℕ} [NeZero m] {V W : ℝ → ℝ → ℝ} {g G : ℝ → ℝ}
    {χ χ₀ χ' J B H M A C K K' y₀ δ : ℝ} {Q a : ℕ} (hχ : 0 < χ) (hχ₀ : 0 < χ₀) (hJ : 0 < J)
    (hχ' : χ' = χ₀*J) (hB₀ : 0 ≤ B) (hH₀ : 0 ≤ H) (hM₀ : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (hδ : 0 < δ)
    (hV : ∀ t, Continuous fun k => V k t) (hp : ∀ t, Function.Periodic (fun k => V k t) (2*π))
    (hreg : ∀ N y t k k' : ℝ, y₀ ≤ y → y^Q ≤ N → (1+log N)^14 ≤ y → 0 ≤ t → t ≤ N^3 →
      |k| ≤ π → |k'| ≤ π → |V k t - V k' t| ≤ K*(N^4/y + N^6*y^Q*|k-k'|))
    (hcoef : ∀ᶠ N : ℝ in atTop, ∀ j : ℕ,
      |χ/(4*π)*(∫ θ, cos (j*θ)*V θ (N^3) ∂circleMeasure)/N^2 - χ₀*g (j*(m/N^2))/2| ≤
        K'*(2+j*(m/N^2))^a*N^(-δ))
    (hsin : ∀ᶠ N : ℝ in atTop, ∀ j : ℕ,
      |χ/(4*π)*(∫ θ, sin (j*θ)*V θ (N^3) ∂circleMeasure)/N^2| ≤ K'*(2+j*(m/N^2))^a*N^(-δ))
    (hgc : Continuous g) (hge : Function.Even g) (hgB : ∀ u, |g u| ≤ B)
    (hgH : ∀ u v, |g u - g v| ≤ H*sqrt |u-v|) (hgi : Integrable g)
    (hgw : Integrable fun u => (1+|u|)^(1/16:ℝ)*|g u|) (hgM : ∫ u, (1+|u|)^(1/16:ℝ)*|g u| ≤ M)
    (hgG : ∀ p, ∫ u, cos (p*u)*g u = 2*J*G p) (hG : ∀ p, p^2*|G p| ≤ C)
    (hfold : ∀ t θ, m*(χ*V θ t) = χ'*fold m (fun k => W k t) θ)
    (hW : ∀ k t, Dk k^2*|W k t| ≤ A) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |p| ≤ π*N^2 →
      |W (p/N^2) (N^3)/(2*N^4) - G p| ≤ D*N^(-η) := by
  have hm : 1 ≤ m := NeZero.one_le
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := by linarith
  have hπ := pi_gt_three
  have hχ'₀ : 0 < χ' := by rw [hχ']; positivity
  obtain ⟨η,hη,hscale⟩ := scale_power (y₀ := y₀) hδ Q ((Q+3)*(a+1)) m
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos a))
  obtain ⟨D₁,hD₁⟩ : ∃ D₁, D₁ = χ*K*(1+4*π) + 2*(4*K'*(4*m)^a) +
      χ₀/(2*m)*(3*m*B + 4*m^2*H + 4*m^2*B + 2*M) := ⟨_,rfl⟩
  have hD₁₀ : 0 ≤ D₁ := by rw [hD₁]; positivity
  obtain ⟨A',hA'⟩ : ∃ A', A' = |m*(A/(2 - 2*cos (1/m)))| := ⟨_,rfl⟩
  have hA'₀ : 0 ≤ A' := by rw [hA']; positivity
  refine ⟨η,m/χ'*D₁ + A' + A*π^2/8 + C + 1,hη,by positivity,?_⟩
  filter_upwards [hscale,hcoef,hsin] with N ⟨y,hy₀,hy,hN,hmN,hyN,hlog,w₁,w₂,w₃,w₄⟩ hcoef hsin p hpN
  have hN₀ : 0 < N := by linarith
  have hyp : 0 < y := by linarith
  obtain ⟨w,hw⟩ : ∃ w, w = N^(-η) := ⟨_,rfl⟩
  rw [← hw] at w₁ w₂ w₃ w₄ ⊢
  have hw₀ : 0 ≤ w := le_trans (by positivity) w₁
  rcases le_or_gt |p| y with hpy | hpy
  · -- small momenta
    obtain ⟨L,hL₀,hL₁,hL₂⟩ := order_exists (Q := Q) hN hy
    have hyN' : y ≤ N := (le_self_pow₀ hy (Nat.succ_ne_zero _)).trans hyN
    have hhN : (m:ℝ)/N^2*N^2 = m := by field_simp
    have hsmall : |p*(m/N^2)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)/N^2),mul_div_assoc',
        div_le_one (by positivity),sq]
      exact mul_le_mul (hpy.trans hyN') hmN hm₀.le hN₀.le
    have hmod := modulus_periodic (hp (N^3)) (a := K*(N^4/y)) (b := K*(N^6*y^Q)) (by positivity)
      (by positivity) (fun k l hk hl => (hreg N y (N^3) k l hy₀
        ((pow_le_pow_right₀ hy (by omega)).trans hyN) hlog (by positivity) le_rfl hk hl).trans
          (le_of_eq (by ring))) (hsmall.trans (by linarith : (1:ℝ) ≤ π))
    have hlat := lattice_sum hgc hge hgB hH₀ hgH hgi hgw hgM hL₀
      (by positivity : 0 < (m:ℝ)/N^2) p
    have hjL (j : ℕ) (hj : j < L) : K'*(2+j*(m/N^2))^a*N^(-δ) ≤ K'*(2+L*(m/N^2))^a*N^(-δ) := by
      have : (j:ℝ) ≤ L := by exact_mod_cast hj.le
      gcongr
    have h₁ := cell_error (hV (N^3)) (hp (N^3)) (g := g) hχ hχ₀ hN₀
      (by positivity : 0 < (m:ℝ)/N^2) (by positivity) hmod hL₀
      (e₁ := K'*(2+L*(m/N^2))^a*N^(-δ)) (fun j hj => (hcoef j).trans (hjL j hj))
      (fun j hj => (hsin j).trans (hjL j hj)) hlat
    rw [hgG,hhN] at h₁
    have h₂ := mean_rate hχ.le hK hN hy hyN hlog hL₁ hL₂
    have h₃ := coefficient_rate (a := a) (e := N^(-δ)) (w := w) hm hK' hN hy (by positivity) hL₂ w₂
    have h₃' : L/N^2*(4*(K'*(2+L*(m/N^2))^a*N^(-δ))) ≤ 2*(4*K'*(4*m)^a)*w := by
      linarith [show L/N^2*(4*(K'*(2+L*(m/N^2))^a*N^(-δ))) =
        2*(L/N^2*(2*(K'*(2+L*(m/N^2))^a*N^(-δ)))) by ring]
    have h₄ := lattice_rate (w := w) hm hB₀ hH₀ hM₀ hN hy hpy hL₁ hL₂ w₃ w₄
    have h₅ : |χ*V (p*(m/N^2)) (N^3)/(2*N^4) - χ'/m*G p| ≤ D₁*w := by
      have e : χ₀/(2*m)*(2*J*G p) = χ'/m*G p := by rw [hχ']; field_simp
      rw [e] at h₁
      refine h₁.trans ((add_le_add (add_le_add (h₂.trans (mul_le_mul_of_nonneg_left w₁
        (by positivity))) h₃') (mul_le_mul_of_nonneg_left h₄ (by positivity))).trans (le_of_eq ?_))
      rw [hD₁]; ring
    have h₆ := site_error hχ'₀ hA (fun k => hW k (N^3)) hN₀ hsmall (hfold (N^3) _) h₅
    refine h₆.trans ?_
    have h₇ : 1/N^4 ≤ w := by
      refine le_trans ?_ w₃
      have h₈ : 1 ≤ y^(Q+3) := one_le_pow₀ hy
      exact div_le_div₀ (by positivity) h₈ hN₀ (le_self_pow₀ hN (by norm_num))
    have h₈ : m*(A/(2 - 2*cos (1/m)))/N^4 ≤ A'*w := by
      calc _ ≤ A'*(1/N^4) := by
            rw [hA',mul_one_div]
            exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h₇ hA'₀
    have h₉ : 0 ≤ (A*π^2/8 + C + 1)*w := by positivity
    linarith [show (m/χ'*D₁ + A' + A*π^2/8 + C + 1)*w =
      m/χ'*(D₁*w) + A'*w + (A*π^2/8 + C + 1)*w by ring]
  · -- large momenta
    have hp₀ : 0 < |p| := hyp.trans hpy
    have hp₂ : 0 < p^2 := by rw [← sq_abs]; positivity
    have h₁ : 1/p^2 ≤ w := by
      refine le_trans ?_ w₁
      rw [← sq_abs]
      exact one_div_le_one_div_of_le hyp (hpy.le.trans (le_self_pow₀ (hy.trans hpy.le) two_ne_zero))
    have hk : |p/N^2| ≤ π := by
      rw [abs_div,abs_of_pos (by positivity : 0 < N^2),div_le_iff₀ (by positivity)]
      exact hpN
    have h₂ := pow_le_pow_left₀ (by positivity) (Dk_ge_abs_jordan hk) 2
    have h₅ : |W (p/N^2) (N^3)/(2*N^4)| ≤ A*π^2/8*(1/p^2) := by
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*N^4)]
      have h₆ := (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans (hW (p/N^2) (N^3))
      rw [mul_pow,sq_abs,div_pow,div_pow] at h₆
      have h₇ : 2^2/π^2*(p^2/(N^2)^2)*|W (p/N^2) (N^3)| =
          |W (p/N^2) (N^3)|/(2*N^4)*(8*p^2/π^2) := by field_simp; ring
      rw [h₇] at h₆
      have h₈ := (le_div_iff₀ (by positivity)).mpr h₆
      refine h₈.trans (le_of_eq ?_)
      field_simp
    have h₆ : |G p| ≤ C*(1/p^2) := by
      rw [mul_one_div,le_div_iff₀ hp₂,mul_comm]; exact hG p
    have h₈ : A*π^2/8*(1/p^2) ≤ A*π^2/8*w := mul_le_mul_of_nonneg_left h₁ (by positivity)
    have h₉ : C*(1/p^2) ≤ C*w := mul_le_mul_of_nonneg_left h₁ hC
    refine (abs_sub _ _).trans ?_
    have h₁₀ : 0 ≤ (m/χ'*D₁ + A' + 1)*w := by positivity
    linarith [show (m/χ'*D₁ + A' + A*π^2/8 + C + 1)*w =
      (m/χ'*D₁ + A' + 1)*w + A*π^2/8*w + C*w by ring]

end Kpz.ThermalPressure.Fejer
