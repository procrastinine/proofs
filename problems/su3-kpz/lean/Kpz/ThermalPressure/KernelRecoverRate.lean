import Kpz.ThermalPressure.KernelRecover
import Kpz.ThermalPressure.RecoverBounds

/-!
# The rate of the resolution of the time frequency

For a momentum hat of half width `hψ ≥ N^{-a}` and a cutoff scale `2 ≤ M ≤ N`,
the parameters of the resolution can be chosen as powers of `N`. The mean
deviation of the time frequency from its band approximation, weighted by the
hat, is then at most `C hψ (σ² (1 + |J| M) (1 + log N)^14 + N^{-L})`, where
`σ` is the distance of the centre of the hat to zero plus its half width and
`J` is the time factor of the weights.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalPressure.Kernel

/-- The size of the words of rows is exponential in the support. -/
lemma wordSize_log {p m : ℕ} {G b : ℝ} (hG : 0 ≤ G) (hb : 0 ≤ b) (r : ℕ) :
    Real.log (1 + Rows.wordSize p m G r 1 b) ≤
      (r+1)*(8*Real.log (1 + G^m*G^m) + 4*Real.log (1 + ((p^m:ℕ):ℝ))) + Real.log (1 + 4*b) := by
  unfold Rows.wordSize
  set P : ℝ := ((p^m:ℕ):ℝ) with hP
  have hP₀ : 0 ≤ P := Nat.cast_nonneg _
  have hX : 0 ≤ G^m*G^m := by positivity
  have h₁ := RowSum.log_one_add_mul_le (x := ((G^m*G^m)^(r+1))^8)
    (y := (2 * P^(2*r+1) * 1) * (2 * P^(2*r+1) * b)) (by positivity) (by positivity)
  have h₂ : Real.log (1 + ((G^m*G^m)^(r+1))^8) ≤ (r+1)*(8*Real.log (1 + G^m*G^m)) := by
    rw [← pow_mul]
    refine (RowSum.log_one_add_pow_le hX (by omega)).trans_eq ?_
    push_cast; ring
  have h₃ : (2 * P^(2*r+1) * 1) * (2 * P^(2*r+1) * b) = P^(4*r+2) * (4*b) := by ring
  have h₄ : Real.log (1 + P^(4*r+2) * (4*b)) ≤ (r+1)*(4*Real.log (1 + P)) + Real.log (1 + 4*b) := by
    refine (RowSum.log_one_add_mul_le (by positivity) (by positivity)).trans ?_
    have := RowSum.log_one_add_pow_le hP₀ (n := 4*r+2) (by omega)
    have hl : 0 ≤ Real.log (1 + P) := Real.log_nonneg (by linarith)
    push_cast at this
    nlinarith
  rw [h₃] at h₁ ⊢
  linarith

section Arith

/-- The logarithm of a quantity of polynomial size. -/
lemma log_poly_le {C s x : ℝ} (hC : 0 ≤ C) (hs : 1 ≤ s) (hx : 0 ≤ x) {q : ℕ} (h : x ≤ C*s^q) :
    Real.log (1+x) ≤ Real.log (1+C) + q*Real.log s := by
  have hsq : 1 ≤ s^q := one_le_pow₀ hs
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by nlinarith)

/-- The aperture `η = min(δr,1)/(4s(1+S)²)` of the resolution, for a sum `S` of polynomial size. -/
lemma eta_bounds {δr CS : ℝ} (hδr : 0 < δr) (hC : 0 ≤ CS) (q : ℕ) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ {s S : ℝ}, 1 ≤ s → 0 ≤ S → S ≤ CS*s^q →
      0 < min δr 1/(4*s*(1+S)^2) ∧ min δr 1/(4*s*(1+S)^2) ≤ 1/(4*s) ∧
      min δr 1/(4*s*(1+S)^2) ≤ δr/(1+S)^2 ∧
      -Real.log (min δr 1/(4*s*(1+S)^2)) ≤ Cη*(1 + Real.log s) := by
  set x := min δr 1 with hx
  have hx0 : 0 < x := lt_min hδr one_pos
  have hx1 : x ≤ 1 := min_le_right _ _
  have hlx : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have hlC := Real.log_nonneg (show (1:ℝ) ≤ 1 + CS by linarith)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hc₀ : 0 ≤ Real.log 4 - Real.log x + 2*Real.log (1+CS) := by linarith
  refine ⟨Real.log 4 - Real.log x + 2*Real.log (1+CS) + 1 + 2*q, by positivity,
    fun {s S} hs hS hSC => ?_⟩
  have hs0 : 0 < s := by linarith
  have hls := Real.log_nonneg hs
  have h1S : 1 ≤ (1+S)^2 := one_le_pow₀ (by linarith)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1S (by positivity : (0:ℝ) ≤ 4*s)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : x ≤ δr := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_right (show x ≤ 4*s*δr by nlinarith) (sq_nonneg (1+S))]
  · have e₁ : Real.log (4*s*(1+S)^2) = Real.log 4 + Real.log s + 2*Real.log (1+S) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hs0.ne',
        Real.log_pow]
      push_cast; ring
    rw [Real.log_div hx0.ne' (by positivity), e₁]
    have h := log_poly_le hC hs hS hSC
    nlinarith [mul_nonneg hc₀ hls]

/-- The aperture cost at the aperture `1 - η`. -/
lemma aperture_bounds {Z Cη : ℝ} (hZ : 0 ≤ Z) (hCη : 0 ≤ Cη) (p : ℕ) :
    ∃ CW : ℝ, 0 ≤ CW ∧ ∀ {s M η : ℝ}, 1 ≤ s → 1 ≤ M → M ≤ s → 0 < η → η ≤ 1 →
      -Real.log η ≤ Cη*(1 + Real.log s) →
      1 ≤ Joint.Continuation.apertureCost Z p (3*M) (1-η) ∧
      Real.log (Joint.Continuation.apertureCost Z p (3*M) (1-η)) ≤ CW*(1 + Real.log s) := by
  have hl6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hlZ := Real.log_nonneg (show (1:ℝ) ≤ 1 + 8*Z by linarith)
  refine ⟨Real.log (1+8*Z) + p*(Real.log 6 + 1 + Cη), by positivity,
    fun {s M η} hs hM hMs hη hη1 hlη => ?_⟩
  unfold Joint.Continuation.apertureCost
  rw [sub_sub_cancel]
  have hy : (1:ℝ) ≤ 2*(3*M)/η := by rw [le_div_iff₀ hη]; linarith
  have hyp : 1 ≤ (2*(3*M)/η)^p := one_le_pow₀ hy
  have h8 : 0 ≤ 8*Z := by positivity
  refine ⟨by nlinarith, ?_⟩
  have hle : 1 + 8*Z*(2*(3*M)/η)^p ≤ (1+8*Z)*(2*(3*M)/η)^p := by nlinarith
  refine (Real.log_le_log (by positivity) hle).trans ?_
  have hls := Real.log_nonneg hs
  have hM6 : Real.log (2*(3*M)) ≤ Real.log 6 + Real.log s := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by positivity) hη.ne']
  have hp : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have h₁ : Real.log (2*(3*M)) - Real.log η ≤ (Real.log 6 + 1 + Cη)*(1 + Real.log s) := by
    nlinarith [mul_nonneg hl6 hls]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp
  nlinarith [mul_nonneg hlZ hls]

/-- The number of dyadic scales. -/
lemma dyadic_bounds {x : ℝ} (hx : 1 ≤ x) :
    x ≤ 2^(⌈Real.logb 2 x⌉₊) ∧ (⌈Real.logb 2 x⌉₊ : ℝ) ≤ 2*Real.log x + 1 := by
  have hl : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  constructor
  · calc x = 2^(Real.logb 2 x) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ (2:ℝ)^((⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  · have h1 := (Nat.ceil_lt_add_one hl).le
    have h2 : Real.logb 2 x ≤ 2*Real.log x := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9
      have := Real.log_nonneg hx
      nlinarith
    linarith

/-- The square of the rate of the window, for a length of logarithmic size. -/
lemma rate_sq_le {J CL : ℝ} {hψ σ L ℓ : ℝ} (hh : 0 ≤ hψ) (hL : 1 ≤ L) (hℓ : 1 ≤ ℓ)
    (hlL : Real.log L ≤ CL*ℓ) :
    (Joint.rate hψ σ (HalfLine.budget (4*J) L))^2 ≤
      256*((32+Real.exp 2)*(4*J)^2*(1+CL)^5)^2 * (hψ*σ^2*ℓ^10) := by
  unfold Joint.rate HalfLine.budget
  have hl0 := Real.log_nonneg hL
  have h1 : 1 + Real.log L ≤ (1+CL)*ℓ := by nlinarith
  have h5 : (1 + Real.log L)^5 ≤ ((1+CL)*ℓ)^5 := pow_le_pow_left₀ (by linarith) h1 5
  have hc : 0 ≤ (32+Real.exp 2)*(4*J)^2 := by positivity
  have hK : (32+Real.exp 2)*(4*J)^2*(1+Real.log L)^5 ≤ (32+Real.exp 2)*(4*J)^2*(1+CL)^5*ℓ^5 := by
    rw [mul_assoc _ ((1+CL)^5), ← mul_pow]
    exact mul_le_mul_of_nonneg_left h5 hc
  have hK2 := pow_le_pow_left₀ (by positivity) hK 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hh]
  calc 16^2*hψ*σ^2*((32+Real.exp 2)*(4*J)^2*(1+Real.log L)^5)^2
      ≤ 16^2*hψ*σ^2*((32+Real.exp 2)*(4*J)^2*(1+CL)^5*ℓ^5)^2 := by gcongr
    _ = _ := by ring

/-- The loss of the resolution, for a length and an aperture of logarithmic size. -/
lemma loss_le {T L CL Cη ℓ : ℝ} (hCL : 0 ≤ CL) (hT0 : 0 ≤ T) (hT : T < 1) (hL : 1 ≤ L)
    (hℓ : 1 ≤ ℓ) (hlL : Real.log L ≤ CL*ℓ) (hlT : -Real.log (1-T) ≤ Cη*ℓ) :
    RowSum.loss T L ≤ 8*(CL+2)*Cη*ℓ^2 := by
  unfold RowSum.loss
  have hl0 := Real.log_nonneg hL
  have hlT₀ : 0 ≤ -Real.log (1-T) := neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  have h1 : (Real.log L + 2)/2 + 1 ≤ (CL+2)*ℓ := by nlinarith [mul_nonneg hCL (by linarith : (0:ℝ) ≤ ℓ)]
  calc 8*((Real.log L + 2)/2 + 1)*(-Real.log (1-T)) ≤ 8*((CL+2)*ℓ)*(Cη*ℓ) := by gcongr
    _ = _ := by ring

/-- The error of the sine comparison in the price, for a sine bound of size `N^(2q)/s²`. -/
lemma eps_le {G V Cr X Y CG CV N s : ℝ} {q : ℕ} (hG : 0 ≤ G) (hGC : G ≤ CG*N^2)
    (hVC : V ≤ CV*N^(2*q)/s^2) (hCr : 0 ≤ Cr) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X*Y ≤ 1/s)
    (hN : 1 ≤ N) (hs : 1 ≤ s) (hCV : 0 ≤ CV) :
    G * (2 * Real.sqrt V + Cr * (2 + Real.sqrt V) * X * Y) ≤
      CG*(2*Real.sqrt CV + Cr*(2 + Real.sqrt CV)) * N^(q+2)/s := by
  have hs0 : 0 < s := by linarith
  have hNq : 1 ≤ N^q := one_le_pow₀ hN
  have hsV : Real.sqrt V ≤ Real.sqrt CV * N^q / s := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hCV, ← pow_mul, mul_comm q 2]
    exact hVC
  have hsV₀ := Real.sqrt_nonneg V
  have hsC := Real.sqrt_nonneg CV
  have hCG : 0 ≤ CG := by
    refine not_lt.mp fun h => ?_
    nlinarith [pow_pos (by linarith : (0:ℝ) < N) 2]
  have hin : 2 * Real.sqrt V + Cr * (2 + Real.sqrt V) * X * Y ≤
      (2*Real.sqrt CV + Cr*(2 + Real.sqrt CV)) * N^q / s := by
    have h1 : Real.sqrt CV * N^q / s ≤ Real.sqrt CV * N^q := div_le_self (by positivity) hs
    have h2 : 2 + Real.sqrt V ≤ (2 + Real.sqrt CV)*N^q := by nlinarith
    have h3 : Cr * (2 + Real.sqrt V) * X * Y ≤ Cr * ((2 + Real.sqrt CV)*N^q) * (1/s) := by
      rw [mul_assoc (Cr * (2 + Real.sqrt V))]
      gcongr
    calc _ ≤ 2 * (Real.sqrt CV * N^q / s) + Cr * ((2 + Real.sqrt CV)*N^q) * (1/s) := by linarith
      _ = _ := by ring
  calc G * (2 * Real.sqrt V + Cr * (2 + Real.sqrt V) * X * Y)
      ≤ (CG*N^2) * ((2*Real.sqrt CV + Cr*(2 + Real.sqrt CV)) * N^q / s) := by
        gcongr
    _ = _ := by ring

/-- The main part of the price under the choice of parameters of the rate. -/
lemma rate_main {d : ℕ} {A₀ K₀ c₀ JT Jw Cη CL Cj : ℝ} (hA₀ : 0 ≤ A₀) (hK₀ : 0 ≤ K₀)
    (hc₀ : 0 ≤ c₀) (hJT : 0 ≤ JT) (hCη : 0 ≤ Cη) (hCL : 0 ≤ CL) (hCj : 0 ≤ Cj) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ {N hψ σ M T L ℓ : ℝ} {j : ℕ}, 1 ≤ N → ℓ = 1 + Real.log N → 0 < hψ →
      0 ≤ σ → 1 ≤ M → M ≤ N → 1/2 ≤ T → 0 < 1-T → -Real.log (1-T) ≤ Cη*ℓ → 1 ≤ L →
      Real.log L ≤ CL*ℓ → (j:ℝ) ≤ Cj*ℓ →
      (j:ℝ)*(Real.pi^2/4*((RowSum.loss T L + K₀ + 11)*
        (Joint.rate hψ σ (HalfLine.budget (4*Jw) L))^2*
        (Real.pi*A₀*d*(1 + Real.log (3*M) + 3*JT*M)) +
        c₀ * ((Real.pi^3/24)*(Joint.rate hψ σ (HalfLine.budget (4*Jw) L))^2*1))) ≤
      Cm*(hψ*σ^2*(1+JT*M)*ℓ^14) := by
  have hπ := Real.pi_pos
  set CD := 256*((32+Real.exp 2)*(4*Jw)^2*(1+CL)^5)^2 with hCD
  set Cx := 8*(CL+2)*Cη + K₀ + 11 with hCx
  have hCD0 : 0 ≤ CD := by positivity
  have hCx0 : 0 ≤ Cx := by positivity
  refine ⟨Cj*(Real.pi^2/4)*(Cx*CD*(Real.pi*A₀*d*3) + c₀*((Real.pi^3/24)*CD)), by positivity,
    fun {N hψ σ M T L ℓ j} hN hℓ hψ0 hσ hM hMN hT hT0 hlT hL hlL hj => ?_⟩
  set D2 := (Joint.rate hψ σ (HalfLine.budget (4*Jw) L))^2 with hD2
  have hlN := Real.log_nonneg hN
  have hN0 : 0 < N := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hD : D2 ≤ CD*(hψ*σ^2*ℓ^10) := rate_sq_le (J := Jw) hψ0.le hL hℓ1 hlL
  have hD0 : 0 ≤ D2 := sq_nonneg _
  have hlo := loss_le hCL (by linarith) (by linarith) hL hℓ1 hlL hlT
  have hlo0 : 0 ≤ RowSum.loss T L := RowSum.loss_nonneg hT (by linarith) hL
  have hℓ2 : 1 ≤ ℓ^2 := one_le_pow₀ hℓ1
  have hlog3 : 1 + Real.log (3*M) + 3*JT*M ≤ 3*ℓ*(1+JT*M) := by
    have h3 : Real.log (3*M) ≤ Real.log 3 + Real.log N := by
      rw [← Real.log_mul (by norm_num) hN0.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have hl3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
    have hJM : 0 ≤ JT*M := by positivity
    have := mul_le_mul_of_nonneg_left hℓ1 hJM
    linarith
  have hlog30 : 0 ≤ 1 + Real.log (3*M) + 3*JT*M := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 3*M by linarith)
    positivity
  have hX : RowSum.loss T L + K₀ + 11 ≤ Cx*ℓ^2 := by
    have := mul_le_mul_of_nonneg_left hℓ2 (by positivity : (0:ℝ) ≤ K₀ + 11)
    rw [hCx]; linarith
  have hA : (RowSum.loss T L + K₀ + 11)*D2*(Real.pi*A₀*d*(1 + Real.log (3*M) + 3*JT*M)) ≤
      (Cx*ℓ^2)*(CD*(hψ*σ^2*ℓ^10))*(Real.pi*A₀*d*(3*ℓ*(1+JT*M))) :=
    mul_le_mul (mul_le_mul hX hD hD0 (by positivity)) (mul_le_mul_of_nonneg_left hlog3
      (by positivity)) (mul_nonneg (by positivity) hlog30) (by positivity)
  have hB : c₀ * ((Real.pi^3/24)*D2*1) ≤ c₀ * ((Real.pi^3/24)*(CD*(hψ*σ^2*ℓ^10))*1) := by
    gcongr
  have h11 : ℓ^11 ≤ (1+JT*M)*ℓ^14 := by
    have h1 : ℓ^11 ≤ ℓ^14 := pow_le_pow_right₀ hℓ1 (by norm_num)
    have h2 : 0 ≤ JT*M*ℓ^14 := by positivity
    linarith
  have hAB0 : 0 ≤ (RowSum.loss T L + K₀ + 11)*D2*(Real.pi*A₀*d*(1 + Real.log (3*M) + 3*JT*M)) +
      c₀ * ((Real.pi^3/24)*D2*1) :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) hD0) (mul_nonneg (by positivity) hlog30))
      (by positivity)
  have hfirst : (j:ℝ)*(Real.pi^2/4*((RowSum.loss T L + K₀ + 11)*D2*
      (Real.pi*A₀*d*(1 + Real.log (3*M) + 3*JT*M)) + c₀ * ((Real.pi^3/24)*D2*1))) ≤
      (Cj*ℓ)*(Real.pi^2/4*((Cx*ℓ^2)*(CD*(hψ*σ^2*ℓ^10))*(Real.pi*A₀*d*(3*ℓ*(1+JT*M))) +
        c₀ * ((Real.pi^3/24)*(CD*(hψ*σ^2*ℓ^10))*1))) := by
    refine mul_le_mul hj ?_ (mul_nonneg (by positivity) hAB0) (by positivity)
    have := add_le_add hA hB
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have e1 : (Cj*ℓ)*(Real.pi^2/4*((Cx*ℓ^2)*(CD*(hψ*σ^2*ℓ^10))*(Real.pi*A₀*d*(3*ℓ*(1+JT*M))) +
        c₀ * ((Real.pi^3/24)*(CD*(hψ*σ^2*ℓ^10))*1))) =
      Cj*(Real.pi^2/4)*(Cx*CD*(Real.pi*A₀*d*3))*(hψ*σ^2*(1+JT*M)*ℓ^14) +
        Cj*(Real.pi^2/4)*(c₀*((Real.pi^3/24)*CD))*(hψ*σ^2)*ℓ^11 := by ring
  have e2 : Cj*(Real.pi^2/4)*(c₀*((Real.pi^3/24)*CD))*(hψ*σ^2)*ℓ^11 ≤
      Cj*(Real.pi^2/4)*(c₀*((Real.pi^3/24)*CD))*(hψ*σ^2)*((1+JT*M)*ℓ^14) :=
    mul_le_mul_of_nonneg_left h11 (by positivity)
  have e3 : Cj*(Real.pi^2/4)*(Cx*CD*(Real.pi*A₀*d*3))*(hψ*σ^2*(1+JT*M)*ℓ^14) +
        Cj*(Real.pi^2/4)*(c₀*((Real.pi^3/24)*CD))*(hψ*σ^2)*((1+JT*M)*ℓ^14) =
      Cj*(Real.pi^2/4)*(Cx*CD*(Real.pi*A₀*d*3) + c₀*((Real.pi^3/24)*CD))*
        (hψ*σ^2*(1+JT*M)*ℓ^14) := by ring
  linarith

/-- The remaining part of the price under the choice of parameters of the rate. -/
lemma rate_small {d : ℕ} {E₀ U₀ C₂ Cη CW Cj Cε : ℝ} (hE₀ : 0 ≤ E₀) (hC₂ : 0 ≤ C₂)
    (hCη : 0 ≤ Cη) (hCW : 0 ≤ CW) (hCj : 0 ≤ Cj) (hCε : 0 ≤ Cε) (q : ℕ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ {N M T W ε P s ℓ : ℝ} {j : ℕ}, 1 ≤ N → ℓ = 1 + Real.log N → 1 ≤ s →
      1 ≤ M → M ≤ N → 1/2 ≤ T → 0 < 1-T → 1-T ≤ 1/s → -Real.log (1-T) ≤ Cη*ℓ → 1 ≤ W →
      Real.log W ≤ CW*ℓ → W*s^3 ≤ 2^j → (j:ℝ) ≤ Cj*ℓ → 0 ≤ ε → ε ≤ Cε*N^q/s → 0 ≤ P →
      P ≤ C₂*W →
      1/s^2 + (2*P + 2*((3*d*Real.pi)*U₀)^2)/(1/s^2*2^j) +
        (j:ℝ)*(Real.pi^2/4*(d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*
          (-Real.log (1-T))))) + ε)) ≤ Cs*(N^(q+4)/s) := by
  have hπ := Real.pi_pos
  set Cu := 3*d*E₀*(Real.pi + 16*(CW+4)*Cη) with hCu
  have hCu0 : 0 ≤ Cu := by positivity
  refine ⟨1 + (2*C₂ + 2*((3*d*Real.pi)*U₀)^2) + Cj*(Real.pi^2/4)*(Cu + Cε), by positivity,
    fun {N M T W ε P s ℓ j} hN hℓ hs1 hM hMN hT hT0 hTs hlT hW hlW hj2 hj hε hεC hP hPC => ?_⟩
  have hlN := Real.log_nonneg hN
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓN : ℓ ≤ N := by have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < N); linarith
  have hs0 : 0 < s := by linarith
  have hlT0 : 0 ≤ -Real.log (1-T) := neg_nonneg.mpr (Real.log_nonpos hT0.le (by linarith))
  have hlW0 := Real.log_nonneg hW
  have hNq : 1 ≤ N^(q+4) := one_le_pow₀ hN
  have hq4 : ℓ^3*N ≤ N^(q+4) := by
    calc ℓ^3*N ≤ N^3*N := by gcongr
      _ = N^4 := by ring
      _ ≤ N^(q+4) := pow_le_pow_right₀ hN (by omega)
  have hq1 : ℓ*N^q ≤ N^(q+4) := by
    calc ℓ*N^q ≤ N*N^q := by gcongr
      _ = N^(q+1) := by ring
      _ ≤ N^(q+4) := pow_le_pow_right₀ hN (by omega)
  have h1 : 1/s^2 ≤ 1/s := by
    rw [div_le_div_iff₀ (by positivity) hs0, one_mul, one_mul]
    nlinarith
  have hWs : W*s ≤ 1/s^2*2^j := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc W*s*s^2 = W*s^3 := by ring
      _ ≤ 2^j := hj2
  have hc0 : 0 ≤ ((3*d*Real.pi)*U₀)^2 := sq_nonneg _
  have h2 : (2*P + 2*((3*d*Real.pi)*U₀)^2)/(1/s^2*2^j) ≤
      (2*C₂ + 2*((3*d*Real.pi)*U₀)^2)/s := by
    have hnum : 2*P + 2*((3*d*Real.pi)*U₀)^2 ≤ (2*C₂ + 2*((3*d*Real.pi)*U₀)^2)*W := by
      have := mul_le_mul_of_nonneg_left hW hc0
      linarith
    calc (2*P + 2*((3*d*Real.pi)*U₀)^2)/(1/s^2*2^j)
        ≤ (2*P + 2*((3*d*Real.pi)*U₀)^2)/(W*s) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hWs
      _ ≤ ((2*C₂ + 2*((3*d*Real.pi)*U₀)^2)*W)/(W*s) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (2*C₂ + 2*((3*d*Real.pi)*U₀)^2)/s := by
          rw [mul_comm W s, mul_div_mul_right _ _ (by positivity : W ≠ 0)]
  have h3 : d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*(-Real.log (1-T))))) ≤
      Cu*(N*ℓ^2/s) := by
    have hw : Real.log W + 4 ≤ (CW+4)*ℓ := by
      have := mul_le_mul_of_nonneg_left hℓ1 (by norm_num : (0:ℝ) ≤ 4)
      linarith
    have hw2 : 16*(Real.log W + 4)*(-Real.log (1-T)) ≤ 16*((CW+4)*ℓ)*(Cη*ℓ) := by gcongr
    have hπℓ : Real.pi ≤ Real.pi*ℓ^2 := le_mul_of_one_le_right hπ.le (one_le_pow₀ hℓ1)
    have e1 : Real.pi + 16*(Real.log W + 4)*(-Real.log (1-T)) ≤
        (Real.pi + 16*(CW+4)*Cη)*ℓ^2 := by
      have : 16*((CW+4)*ℓ)*(Cη*ℓ) = 16*(CW+4)*Cη*ℓ^2 := by ring
      have : (Real.pi + 16*(CW+4)*Cη)*ℓ^2 = Real.pi*ℓ^2 + 16*(CW+4)*Cη*ℓ^2 := by ring
      linarith
    have hf0 : 0 ≤ Real.pi + 16*(Real.log W + 4)*(-Real.log (1-T)) := by positivity
    calc d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*(-Real.log (1-T)))))
        ≤ d*(3*N)*(E₀*((1/s)*((Real.pi + 16*(CW+4)*Cη)*ℓ^2))) := by gcongr
      _ = Cu*(N*ℓ^2/s) := by rw [hCu]; ring
  have hI0 : 0 ≤ d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*(-Real.log (1-T))))) := by
    positivity
  have h5 : (j:ℝ)*(Real.pi^2/4*(d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*
      (-Real.log (1-T))))) + ε)) ≤ Cj*(Real.pi^2/4)*(Cu + Cε)*(N^(q+4)/s) := by
    have hin : d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*(-Real.log (1-T))))) + ε ≤
        Cu*(N*ℓ^2/s) + Cε*N^q/s := add_le_add h3 hεC
    calc (j:ℝ)*(Real.pi^2/4*(d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*
          (-Real.log (1-T))))) + ε))
        ≤ (Cj*ℓ)*(Real.pi^2/4*(Cu*(N*ℓ^2/s) + Cε*N^q/s)) :=
          mul_le_mul hj (mul_le_mul_of_nonneg_left hin (by positivity)) (by positivity)
            (by positivity)
      _ = Cj*(Real.pi^2/4)*(Cu*(ℓ^3*N) + Cε*(ℓ*N^q))/s := by ring
      _ ≤ Cj*(Real.pi^2/4)*(Cu*N^(q+4) + Cε*N^(q+4))/s := by gcongr
      _ = Cj*(Real.pi^2/4)*(Cu + Cε)*(N^(q+4)/s) := by ring
  have e1 : 1/s ≤ N^(q+4)/s := div_le_div_of_nonneg_right hNq hs0.le
  have e2 : (2*C₂ + 2*((3*d*Real.pi)*U₀)^2)/s ≤
      (2*C₂ + 2*((3*d*Real.pi)*U₀)^2)*(N^(q+4)/s) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hNq) hs0.le
  have e3 : (1 + (2*C₂ + 2*((3*d*Real.pi)*U₀)^2) + Cj*(Real.pi^2/4)*(Cu + Cε))*(N^(q+4)/s) =
      N^(q+4)/s + (2*C₂ + 2*((3*d*Real.pi)*U₀)^2)*(N^(q+4)/s) +
        Cj*(Real.pi^2/4)*(Cu + Cε)*(N^(q+4)/s) := by ring
  linarith

/-- The price of the resolution under the choice of parameters of the rate: the main part is of
order `hψ Λ σ² (1 + |J| M) (1 + log N)^14` when the bill of the rows has an additional factor
`Λ ≥ 1`, and the rest is of order `hψ N^(-L₀)`. -/
lemma rate_scaled {d : ℕ} {E₀ A₀ K₀ U₀ c₀ JT Jw C₂ Cη CW CL Cj Cε : ℝ} (hE₀ : 0 ≤ E₀)
    (hA₀ : 0 ≤ A₀) (hK₀ : 0 ≤ K₀) (hc₀ : 0 ≤ c₀) (hJT : 0 ≤ JT) (hC₂ : 0 ≤ C₂)
    (hCη : 0 ≤ Cη) (hCW : 0 ≤ CW) (hCL : 0 ≤ CL) (hCj : 0 ≤ Cj) (hCε : 0 ≤ Cε) (q a L₀ : ℕ) :
    ∃ C₀ : ℝ, ∀ {Λ N hψ σ M T W L ε P s : ℝ} {j : ℕ}, 1 ≤ Λ →
      1 ≤ N → s = N^(q+4+a+L₀) → 0 < hψ → 1 ≤ hψ*N^a → 0 ≤ σ → 1 ≤ M → M ≤ N →
      1/2 ≤ T → 0 < 1-T → 1-T ≤ 1/s → -Real.log (1-T) ≤ Cη*(1+Real.log N) →
      1 ≤ W → Real.log W ≤ CW*(1+Real.log N) → 1 ≤ L → Real.log L ≤ CL*(1+Real.log N) →
      W*s^3 ≤ 2^j → (j:ℝ) ≤ Cj*(1+Real.log N) → 0 ≤ ε → ε ≤ Cε*N^q/s → 0 ≤ P → P ≤ C₂*W →
      1/s^2 + (2*P + 2*((3*d*Real.pi)*U₀)^2)/(1/s^2*2^j) +
        j*(Real.pi^2/4*(d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*(-Real.log (1-T))))) +
          (RowSum.loss T L + K₀ + 11)*(Joint.rate hψ σ (HalfLine.budget (4*Jw) L))^2*
            (Λ*(Real.pi*A₀*d*(1 + Real.log (3*M) + 3*JT*M))) +
          c₀ * ((Real.pi^3/24)*(Joint.rate hψ σ (HalfLine.budget (4*Jw) L))^2*1) + ε)) ≤
        C₀*hψ*(Λ*(σ^2*(1+JT*M)*(1+Real.log N)^14) + 1/N^L₀) := by
  obtain ⟨Cmain,hCm0,hmain⟩ := rate_main (d := d) (JT := JT) (Jw := Jw) hA₀ hK₀ hc₀ hJT hCη hCL hCj
  obtain ⟨Csmall,hCs0,hsmall⟩ := rate_small (d := d) (U₀ := U₀) hE₀ hC₂ hCη hCW hCj hCε q
  refine ⟨Cmain + Csmall, fun {Λ N hψ σ M T W L ε P s j} hΛ hN hs hψ0 hψN hσ hM hMN hT hT0 hTs hlT
    hW hlW hL hlL hj2 hj hε hεC hP hPC => ?_⟩
  have hs1 : 1 ≤ s := hs ▸ one_le_pow₀ hN
  have hmain := hmain hN rfl hψ0 hσ hM hMN hT hT0 hlT hL hlL hj
  have hsmall := hsmall hN rfl hs1 hM hMN hT hT0 hTs hlT hW hlW hj2 hj hε hεC hP hPC
  have hfin : N^(q+4)/s ≤ hψ/N^L₀ := by
    have hs' : s = N^(q+4)*N^a*N^L₀ := by rw [hs]; ring
    rw [hs', div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hψN (by positivity : (0:ℝ) ≤ N^(q+4)*N^L₀)
    calc N^(q+4)*N^L₀ = N^(q+4)*N^L₀*1 := by ring
      _ ≤ N^(q+4)*N^L₀*(hψ*N^a) := this
      _ = hψ*(N^(q+4)*N^a*N^L₀) := by ring
  set ℓ := 1 + Real.log N with hℓ
  have hQ0 : 0 ≤ hψ*σ^2*(1+JT*M)*ℓ^14 := by
    have := Real.log_nonneg hN
    positivity
  have hR0 : 0 ≤ hψ/N^L₀ := by
    have : (0:ℝ) < N := by linarith
    positivity
  have hf2 := mul_le_mul_of_nonneg_left hfin hCs0
  set Bl := Real.pi*A₀*d*(1 + Real.log (3*M) + 3*JT*M)
  set X := (RowSum.loss T L + K₀ + 11)*(Joint.rate hψ σ (HalfLine.budget (4*Jw) L))^2
  set Y := c₀ * ((Real.pi^3/24)*(Joint.rate hψ σ (HalfLine.budget (4*Jw) L))^2*1)
  have hY : 0 ≤ Y := by positivity
  have hscale : (j:ℝ)*(Real.pi^2/4*(X*(Λ*Bl) + Y)) ≤ Λ*((j:ℝ)*(Real.pi^2/4*(X*Bl + Y))) := by
    have h1 : X*(Λ*Bl) + Y ≤ Λ*(X*Bl + Y) := by
      have h0 : Y ≤ Λ*Y := le_mul_of_one_le_left hY hΛ
      calc X*(Λ*Bl) + Y ≤ X*(Λ*Bl) + Λ*Y := add_le_add le_rfl h0
        _ = Λ*(X*Bl + Y) := by ring
    calc (j:ℝ)*(Real.pi^2/4*(X*(Λ*Bl) + Y)) ≤ (j:ℝ)*(Real.pi^2/4*(Λ*(X*Bl + Y))) := by gcongr
      _ = _ := by ring
  have hmain' := hscale.trans (mul_le_mul_of_nonneg_left hmain (by linarith : 0 ≤ Λ))
  have e : (Cmain + Csmall)*hψ*(Λ*(σ^2*(1+JT*M)*ℓ^14) + 1/N^L₀) =
      Λ*(Cmain*(hψ*σ^2*(1+JT*M)*ℓ^14)) + Csmall*(hψ/N^L₀) + Cmain*(hψ/N^L₀) +
        Csmall*(Λ*(hψ*σ^2*(1+JT*M)*ℓ^14)) := by ring
  have e2 : 1/s^2 + (2*P + 2*((3*d*Real.pi)*U₀)^2)/(1/s^2*2^j) +
        j*(Real.pi^2/4*(d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*(-Real.log (1-T))))) +
          X*(Λ*Bl) + Y + ε)) =
      (1/s^2 + (2*P + 2*((3*d*Real.pi)*U₀)^2)/(1/s^2*2^j) +
        (j:ℝ)*(Real.pi^2/4*(d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*
          (-Real.log (1-T))))) + ε))) +
      (j:ℝ)*(Real.pi^2/4*(X*(Λ*Bl) + Y)) := by ring
  rw [e2, e]
  have h3 := mul_nonneg hCm0 hR0
  have h4 := mul_nonneg hCs0 (mul_nonneg (by linarith : 0 ≤ Λ) hQ0)
  refine (add_le_add (hsmall.trans hf2) hmain').trans ?_
  linarith

/-- The price of the resolution under the choice of parameters of the rate: the main part is of
order `hψ σ² (1 + |J| M) (1 + log N)^14`, the rest is of order `hψ N^(-L₀)`. -/
lemma rate_arith {d : ℕ} {E₀ A₀ K₀ U₀ c₀ JT Jw C₂ Cη CW CL Cj Cε : ℝ} (hE₀ : 0 ≤ E₀)
    (hA₀ : 0 ≤ A₀) (hK₀ : 0 ≤ K₀) (hc₀ : 0 ≤ c₀) (hJT : 0 ≤ JT) (hC₂ : 0 ≤ C₂)
    (hCη : 0 ≤ Cη) (hCW : 0 ≤ CW) (hCL : 0 ≤ CL) (hCj : 0 ≤ Cj) (hCε : 0 ≤ Cε) (q a L₀ : ℕ) :
    ∃ C₀ : ℝ, ∀ {N hψ σ M T W L ε P s : ℝ} {j : ℕ},
      1 ≤ N → s = N^(q+4+a+L₀) → 0 < hψ → 1 ≤ hψ*N^a → 0 ≤ σ → 1 ≤ M → M ≤ N →
      1/2 ≤ T → 0 < 1-T → 1-T ≤ 1/s → -Real.log (1-T) ≤ Cη*(1+Real.log N) →
      1 ≤ W → Real.log W ≤ CW*(1+Real.log N) → 1 ≤ L → Real.log L ≤ CL*(1+Real.log N) →
      W*s^3 ≤ 2^j → (j:ℝ) ≤ Cj*(1+Real.log N) → 0 ≤ ε → ε ≤ Cε*N^q/s → 0 ≤ P → P ≤ C₂*W →
      1/s^2 + (2*P + 2*((3*d*Real.pi)*U₀)^2)/(1/s^2*2^j) +
        j*(Real.pi^2/4*(d*(3*M)*(E₀*((1-T)*(Real.pi + 16*(Real.log W + 4)*(-Real.log (1-T))))) +
          (RowSum.loss T L + K₀ + 11)*(Joint.rate hψ σ (HalfLine.budget (4*Jw) L))^2*
            (Real.pi*A₀*d*(1 + Real.log (3*M) + 3*JT*M)) +
          c₀ * ((Real.pi^3/24)*(Joint.rate hψ σ (HalfLine.budget (4*Jw) L))^2*1) + ε)) ≤
        C₀*hψ*(σ^2*(1+JT*M)*(1+Real.log N)^14 + 1/N^L₀) := by
  obtain ⟨C₀,hC₀⟩ := rate_scaled (d := d) (U₀ := U₀) (Jw := Jw) hE₀ hA₀ hK₀ hc₀ hJT hC₂ hCη hCW
    hCL hCj hCε q a L₀
  refine ⟨C₀,?_⟩
  intro N hψ σ M T W L ε P s j hN hs hψ0 hψN hσ hM hMN hT hT0 hTs hlT hW hlW hL hlL hj2 hj hε hεC hP
    hPC
  have h := hC₀ (le_refl (1:ℝ)) hN hs hψ0 hψN hσ hM hMN hT hT0 hTs hlT hW hlW hL hlL hj2 hj hε hεC
    hP hPC
  rwa [one_mul,one_mul] at h

/-- The error of the sine symbol under the choice of parameters of the rate, in terms of the
inverse square `v` of the scale. -/
lemma sine_rate {d : ℕ} {X₁ X₂ U h₀ CB : ℝ} (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (hU : 0 ≤ U)
    (hh₀ : 0 ≤ h₀) (hCB : 0 ≤ CB) (pu q : ℕ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ {N M v B τ h Δ : ℝ} {K : ℕ}, 1 ≤ N → 1 ≤ M → M ≤ N → 0 < v → v ≤ 1 →
      1 ≤ B → B ≤ CB*N^pu → τ*v = 1 → h = h₀*v^3 → Δ = v^4/(1+U) → 1 ≤ (K:ℝ)*v^5 →
      (K:ℝ)*v^5 ≤ 2 →
      X₁*τ*h*B + X₂*h*(8*(Real.log B + 4)) +
        d*(3*M)*τ*(U*Real.pi)*(1/((K:ℝ)*Δ)^(2+q) + 8*(Real.log B + 4)*Δ) +
        d*(3*M)*(2*K)*(2*τ^2*(U*Δ)^2) ≤ Cb*N^(pu+1)*v := by
  have hπ := Real.pi_pos
  set c₁ := X₁*h₀*CB
  set c₂ := 8*X₂*h₀*(CB+4)
  set c₃ := 3*d*U*Real.pi*((1+U)^(2+q) + 8*(CB+4))
  refine ⟨c₁ + c₂ + c₃ + 24*d, by positivity,
    fun {N M v B τ h Δ K} hN hM hMN hv0 hv1 hB hBC hτv hh hΔ hK1 hK2 => ?_⟩
  have hN0 : 0 < N := by linarith
  have hNp : 1 ≤ N^pu := one_le_pow₀ hN
  have hNp1 : N^pu ≤ N^(pu+1) := pow_le_pow_right₀ hN (by omega)
  have hN1 : N ≤ N^(pu+1) := by
    calc N = N^1 := (pow_one N).symm
      _ ≤ N^(pu+1) := pow_le_pow_right₀ hN (by omega)
  have hlB : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlB0 := Real.log_nonneg hB
  have hB4 : Real.log B + 4 ≤ (CB+4)*N^pu := by
    have : 4 ≤ 4*N^pu := by linarith
    linarith
  have hτ0 : 0 < τ := by
    refine not_le.mp fun h0 => ?_
    nlinarith
  have hU1 : 0 < 1 + U := by linarith
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  have hv2 : v^2 ≤ v := by nlinarith
  have hv3 : v^3 ≤ v^2 := by nlinarith [pow_pos hv0 2]
  have hv4 : v^4 ≤ v^3 := by nlinarith [pow_pos hv0 3]
  have hΔ1 : Δ ≤ v^4 := by
    rw [hΔ, div_le_iff₀ hU1]; nlinarith [pow_pos hv0 4]
  -- the four terms
  have t1 : X₁*τ*h*B ≤ c₁*N^(pu+1)*v := by
    have e : X₁*τ*h*B = X₁*h₀*B*v^2*(τ*v) := by rw [hh]; ring
    rw [e, hτv, mul_one]
    calc X₁*h₀*B*v^2 ≤ X₁*h₀*(CB*N^(pu+1))*v := by
          gcongr
          exact hBC.trans (mul_le_mul_of_nonneg_left hNp1 hCB)
      _ = c₁*N^(pu+1)*v := by ring
  have t2 : X₂*h*(8*(Real.log B + 4)) ≤ c₂*N^(pu+1)*v := by
    rw [hh]
    calc X₂*(h₀*v^3)*(8*(Real.log B + 4)) ≤ X₂*(h₀*v)*(8*((CB+4)*N^(pu+1))) := by
          gcongr
          · linarith
          · exact hB4.trans (mul_le_mul_of_nonneg_left hNp1 (by linarith))
      _ = c₂*N^(pu+1)*v := by ring
  have t3 : d*(3*M)*τ*(U*Real.pi)*(1/((K:ℝ)*Δ)^(2+q) + 8*(Real.log B + 4)*Δ) ≤
      c₃*N^(pu+1)*v := by
    have hw : (K:ℝ)*Δ*((1+U)*v) = (K:ℝ)*v^5 := by
      rw [hΔ]; field_simp
    have hKΔ0 : 0 < (K:ℝ)*Δ := by
      refine not_le.mp fun h0 => ?_
      have : (K:ℝ)*Δ*((1+U)*v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
      linarith
    have hKΔ : 1/((K:ℝ)*Δ)^(2+q) ≤ (1+U)^(2+q)*v^(2+q) := by
      rw [div_le_iff₀ (pow_pos hKΔ0 _)]
      calc (1:ℝ) ≤ ((K:ℝ)*v^5)^(2+q) := one_le_pow₀ hK1
        _ = (1+U)^(2+q)*v^(2+q)*((K:ℝ)*Δ)^(2+q) := by
            rw [← hw,← mul_pow,← mul_pow]; congr 1; ring
    have hin : τ*(1/((K:ℝ)*Δ)^(2+q) + 8*(Real.log B + 4)*Δ) ≤
        ((1+U)^(2+q) + 8*(CB+4))*N^pu*v := by
      have h1 : 8*(Real.log B + 4)*Δ ≤ 8*((CB+4)*N^pu)*v^4 := by gcongr
      have h2 : τ*(1/((K:ℝ)*Δ)^(2+q) + 8*(Real.log B + 4)*Δ) ≤
          τ*((1+U)^(2+q)*v^(2+q) + 8*((CB+4)*N^pu)*v^4) := by gcongr
      have e : τ*((1+U)^(2+q)*v^(2+q) + 8*((CB+4)*N^pu)*v^4) =
          ((1+U)^(2+q)*v^(1+q) + 8*((CB+4)*N^pu)*v^3)*(τ*v) := by ring
      rw [e, hτv, mul_one] at h2
      have h3 : (1+U)^(2+q)*v^(1+q) ≤ (1+U)^(2+q)*N^pu*v := by
        have h0 : 0 ≤ (1+U)^(2+q) := by positivity
        have hv' : v^(1+q) ≤ v := pow_le_of_le_one hv0.le hv1 (by omega)
        calc (1+U)^(2+q)*v^(1+q) ≤ (1+U)^(2+q)*v := by gcongr
          _ ≤ (1+U)^(2+q)*N^pu*v := by
            have := mul_le_mul_of_nonneg_left hNp (by positivity : (0:ℝ) ≤ (1+U)^(2+q)*v)
            linarith
      have h4 : 8*((CB+4)*N^pu)*v^3 ≤ 8*((CB+4)*N^pu)*v := by
        have : v^3 ≤ v := hv3.trans hv2
        gcongr
      have e2 : ((1+U)^(2+q) + 8*(CB+4))*N^pu*v = (1+U)^(2+q)*N^pu*v + 8*((CB+4)*N^pu)*v := by ring
      linarith
    calc d*(3*M)*τ*(U*Real.pi)*(1/((K:ℝ)*Δ)^(2+q) + 8*(Real.log B + 4)*Δ)
        = d*(3*M)*(U*Real.pi)*(τ*(1/((K:ℝ)*Δ)^(2+q) + 8*(Real.log B + 4)*Δ)) := by ring
      _ ≤ d*(3*N)*(U*Real.pi)*(((1+U)^(2+q) + 8*(CB+4))*N^pu*v) := by gcongr
      _ = c₃*(N*N^pu)*v := by ring
      _ = c₃*N^(pu+1)*v := by ring
  have t4 : d*(3*M)*(2*K)*(2*τ^2*(U*Δ)^2) ≤ 24*d*N^(pu+1)*v := by
    have hUΔ : U*Δ ≤ v^4 := by
      rw [hΔ, mul_div_assoc', div_le_iff₀ hU1]; nlinarith [pow_pos hv0 4]
    have hUΔ0 : 0 ≤ U*Δ := by positivity
    have hsq : (U*Δ)^2 ≤ (v^4)^2 := pow_le_pow_left₀ hUΔ0 hUΔ 2
    calc d*(3*M)*(2*K)*(2*τ^2*(U*Δ)^2) ≤ d*(3*N)*(2*K)*(2*τ^2*(v^4)^2) := by gcongr
      _ = 12*d*N*((K:ℝ)*v^5)*(τ*v)^2*v := by ring
      _ ≤ 12*d*N*2*1^2*v := by rw [hτv]; gcongr
      _ = 24*d*N*v := by ring
      _ ≤ 24*d*N^(pu+1)*v := by gcongr
  have e : (c₁ + c₂ + c₃ + 24*d)*N^(pu+1)*v =
      c₁*N^(pu+1)*v + c₂*N^(pu+1)*v + c₃*N^(pu+1)*v + 24*d*N^(pu+1)*v := by ring
  rw [e]
  linarith

/-- The logarithm of the weight of the overlaps. -/
lemma log_exp_le {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    Real.log (1 + Real.exp X * Y * Z) ≤ X + Y*Z := by
  have hx : 1 ≤ Real.exp X := Real.one_le_exp hX
  have hYZ : 0 ≤ Y*Z := mul_nonneg hY hZ
  have e : Real.exp X * Y * Z = Real.exp X * (Y*Z) := by ring
  have h1 : 1 + Real.exp X * Y * Z ≤ Real.exp X * (1 + Y*Z) := by
    rw [e]; nlinarith
  refine (Real.log_le_log (by positivity) h1).trans ?_
  rw [Real.log_mul (Real.exp_pos X).ne' (by positivity), Real.log_exp]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Y*Z by positivity)
  linarith

/-- The bound on the logarithm of the overlaps, for parameters of polynomial size. -/
lemma sum_rate {Cs R G₁ G₂ Y Ck Cr CX CZ : ℝ} (hCs : 0 ≤ Cs) (hR : 0 ≤ R) (hG₁ : 0 ≤ G₁)
    (hG₂ : 0 ≤ G₂) (hY : 0 ≤ Y) (hCk : 0 ≤ Ck) (hCr : 0 ≤ Cr) (hCX : 0 ≤ CX) (hCZ : 0 ≤ CZ)
    (qk : ℕ) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∀ {s M kk rr X Z : ℝ}, 1 ≤ s → 1 ≤ M → M ≤ s → 0 ≤ kk → kk ≤ Ck*s^qk →
      0 ≤ rr → rr ≤ Cr*s^4 → 0 ≤ X → X ≤ CX*s^11 → 0 ≤ Z → Z ≤ CZ*s^5 →
      Cs*((3+kk)*(3*M+1)) + (kk+2)*R + ((rr+1)*G₁ + G₂) + (X + Y*Z) ≤ CS*s^(qk+12) := by
  refine ⟨4*Cs*(3+Ck) + (Ck+2)*R + (Cr+1)*G₁ + G₂ + CX + Y*CZ, by positivity,
    fun {s M kk rr X Z} hs hM hMs hk hkC hr hrC hX hXC hZ hZC => ?_⟩
  have hp {j : ℕ} (hj : j ≤ qk+12) : s^j ≤ s^(qk+12) := pow_le_pow_right₀ hs hj
  have h1 : 1 ≤ s^qk := one_le_pow₀ hs
  have hP1 : 1 ≤ s^(qk+12) := one_le_pow₀ hs
  have a1 : Cs*((3+kk)*(3*M+1)) ≤ 4*Cs*(3+Ck)*s^(qk+12) := by
    have e1 : 3 + kk ≤ (3+Ck)*s^qk := by nlinarith
    have e2 : 3*M+1 ≤ 4*s := by linarith
    have e3 : s^qk*s ≤ s^(qk+12) := by rw [← pow_succ]; exact hp (by omega)
    calc Cs*((3+kk)*(3*M+1)) ≤ Cs*(((3+Ck)*s^qk)*(4*s)) := by gcongr
      _ = 4*Cs*(3+Ck)*(s^qk*s) := by ring
      _ ≤ 4*Cs*(3+Ck)*s^(qk+12) := by gcongr
  have a2 : (kk+2)*R ≤ (Ck+2)*R*s^(qk+12) := by
    have e1 : kk + 2 ≤ (Ck+2)*s^qk := by nlinarith
    calc (kk+2)*R ≤ ((Ck+2)*s^qk)*R := by gcongr
      _ = (Ck+2)*R*s^qk := by ring
      _ ≤ (Ck+2)*R*s^(qk+12) := by gcongr; omega
  have a3 : (rr+1)*G₁ ≤ (Cr+1)*G₁*s^(qk+12) := by
    have h4 : 1 ≤ s^4 := one_le_pow₀ hs
    have e1 : rr + 1 ≤ (Cr+1)*s^4 := by nlinarith
    calc (rr+1)*G₁ ≤ ((Cr+1)*s^4)*G₁ := by gcongr
      _ = (Cr+1)*G₁*s^4 := by ring
      _ ≤ (Cr+1)*G₁*s^(qk+12) := by gcongr; omega
  have a4 : G₂ ≤ G₂*s^(qk+12) := le_mul_of_one_le_right hG₂ hP1
  have a5 : X ≤ CX*s^(qk+12) := hXC.trans (by gcongr; omega)
  have a6 : Y*Z ≤ Y*CZ*s^(qk+12) := by
    calc Y*Z ≤ Y*(CZ*s^5) := by gcongr
      _ = Y*CZ*s^5 := by ring
      _ ≤ Y*CZ*s^(qk+12) := by gcongr; omega
  have e : (4*Cs*(3+Ck) + (Ck+2)*R + (Cr+1)*G₁ + G₂ + CX + Y*CZ)*s^(qk+12) =
      4*Cs*(3+Ck)*s^(qk+12) + (Ck+2)*R*s^(qk+12) + (Cr+1)*G₁*s^(qk+12) + G₂*s^(qk+12) +
        CX*s^(qk+12) + Y*CZ*s^(qk+12) := by ring
  rw [e]
  linarith

/-- The Fourier coefficients of a hat, summed over a window of frequencies. -/
lemma hat_sum_le {hψ : ℝ} (hh : 0 < hψ) (h₁ : hψ ≤ 1) (k₀ : ℝ) (Lh : ℕ) :
    ∑ n ∈ Finset.Icc (-(Lh:ℤ)) Lh,
        ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖ ≤
      (2*Lh+1)/hψ := by
  have hterm : ∀ n ∈ Finset.Icc (-(Lh:ℤ)) Lh,
      ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖ ≤ 1/hψ := by
    intro n _
    have hf : ‖fourier n (k₀ : AddCircle (2*Real.pi))‖ = 1 := by
      rw [fourier_apply]; exact Circle.norm_coe _
    rw [norm_mul, Complex.norm_conj, hf, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact RowSum.hatCoeff_le hh h₁ n
  have hc : (Finset.Icc (-(Lh:ℤ)) Lh).card = 2*Lh+1 := by rw [Int.card_Icc]; omega
  calc _ ≤ ∑ n ∈ Finset.Icc (-(Lh:ℤ)) Lh, 1/hψ := Finset.sum_le_sum hterm
    _ = (2*Lh+1)/hψ := by rw [Finset.sum_const, hc, nsmul_eq_mul]; push_cast; ring

/-- The cells of the band density, summed, under the condition on their size. -/
lemma cell_sum_le {d : ℕ} {M δ Δ : ℝ} {b : RowIndex d × ℝ → ℝ} {K : ℕ} (hδ : 0 < δ)
    (h : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K), |δ⁻¹ * SineSymbol.cell b Δ K i k| ≤ 1) :
    δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), |SineSymbol.cell b Δ K i k| ≤
      (rowSupport d M).card * (2*K) := by
  have hδ' : 0 < δ⁻¹ := inv_pos.mpr hδ
  rw [Finset.mul_sum]
  calc ∑ i ∈ rowSupport d M, δ⁻¹ * ∑ k ∈ Finset.range (2*K), |SineSymbol.cell b Δ K i k|
      = ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), |δ⁻¹ * SineSymbol.cell b Δ K i k| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_of_pos hδ']
    _ ≤ ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K), (1:ℝ) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => h i hi k hk
    _ = (rowSupport d M).card * (2*K) := by simp

open ThermalHierarchy in
/-- The length of the words of the resolution, for parameters of polynomial size. -/
lemma word_rate (c : Flows) {h₀ : ℝ} (hh₀ : 0 < h₀) (hh₁ : h₀ ≤ 1) (d : ℕ) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ {s M : ℝ} {K : ℕ}, 1 ≤ s → 1 ≤ M → M ≤ s → (K:ℝ) ≤ 2*s^10 →
      ((SineSymbol.wordBound c 1 (h₀*(1/s^2)^3) (1/s^2)⁻¹ + (rowSupport d M).card*(2*K) : ℕ) : ℝ) ≤
        Ck*s^(6*Frequency.order c 1 + 11) := by
  set o := Frequency.order c 1 with ho
  set Sc := ∑ j ∈ c.support, |c j| with hSc
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨2*(o+1)*(Sc*2^o*(1/h₀)^o + 1) + 12*d, by positivity,
    fun {s M K} hs hM hMs hK => ?_⟩
  have hs0 : 0 < s := by linarith
  have hh : 0 < h₀*(1/s^2)^3 := by positivity
  have hh1 : h₀*(1/s^2)^3 ≤ 1 := by
    have : (1/s^2)^3 ≤ 1 := pow_le_one₀ (by positivity) (by
      rw [div_le_one (by positivity)]; nlinarith)
    nlinarith
  have hw := RowSum.wordBound_le (c := c) (r := 1) hh hh1 (by positivity : (0:ℝ) ≤ (1/s^2)⁻¹)
  have e1 : (1/s^2)⁻¹ = s^2 := by rw [one_div, inv_inv]
  have e2 : 1/(h₀*(1/s^2)^3) = (1/h₀)*s^6 := by field_simp
  rw [e1, e2, mul_pow, ← pow_mul] at hw
  have hso : 1 ≤ s^(6*o+11) := one_le_pow₀ hs
  have hs2 : s^2*s^(6*o) ≤ s^(6*o+11) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hs (by omega)
  have hw' : (SineSymbol.wordBound c 1 (h₀*(1/s^2)^3) (1/s^2)⁻¹ : ℝ) ≤
      2*(o+1)*(Sc*2^o*(1/h₀)^o + 1)*s^(6*o+11) := by
    rw [e1]
    refine hw.trans ?_
    have hA : 0 ≤ Sc*2^o*(1/h₀)^o := by positivity
    calc 2*(o+1)*(s^2*(Sc*2^o*((1/h₀)^o*s^(6*o))) + 1)
        = 2*(o+1)*((Sc*2^o*(1/h₀)^o)*(s^2*s^(6*o)) + 1) := by ring
      _ ≤ 2*(o+1)*((Sc*2^o*(1/h₀)^o)*s^(6*o+11) + 1*s^(6*o+11)) := by
          have h1 : (Sc*2^o*(1/h₀)^o)*(s^2*s^(6*o)) ≤ (Sc*2^o*(1/h₀)^o)*s^(6*o+11) :=
            mul_le_mul_of_nonneg_left hs2 hA
          have h2 : (1:ℝ) ≤ 1*s^(6*o+11) := by rw [one_mul]; exact hso
          exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 2*(o+1)*(Sc*2^o*(1/h₀)^o + 1)*s^(6*o+11) := by ring
  have hcard := RowSum.rowSupport_card (d := d) (by linarith : (0:ℝ) ≤ M)
  have hs11 : s^11 ≤ s^(6*o+11) := pow_le_pow_right₀ hs (by omega)
  have hc : ((rowSupport d M).card : ℝ)*(2*K) ≤ 12*d*s^(6*o+11) := by
    have hcard' : ((rowSupport d M).card : ℝ) ≤ d*(3*s) := hcard.trans (by gcongr)
    calc ((rowSupport d M).card : ℝ)*(2*K) ≤ (d*(3*s))*(2*(2*s^10)) :=
          mul_le_mul hcard' (by linarith) (by positivity) (by positivity)
      _ = 12*d*s^11 := by ring
      _ ≤ 12*d*s^(6*o+11) := by gcongr
  push_cast
  rw [e1] at hw' ⊢
  linarith

end Arith

section Sums

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m} {v : Fin n → ℝ}

variable (hS D hc v) in
/-- The bound on the logarithm of the overlaps of a word sum, split into its parts. -/
lemma Rows.sumBound_split : ∃ R G₁ G₂ : ℝ, 0 ≤ R ∧ 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
    ∀ (Cs M : ℝ) (k rr : ℕ) (Wt : ℝ),
      Rows.sumBound (hS := hS) (D := D) (hc := hc) (v := v) Cs M k rr Wt ≤
        Cs*((3+k)*(3*M+1)) + (k+2)*R + ((rr+1)*G₁ + G₂) + Real.log (1 + Wt) := by
  have hG : 0 ≤ gateCost site := zero_le_one.trans (gateCost_large site)
  have hG1 : 0 ≤ Real.log (1 + gateCost site^m*gateCost site^m) :=
    Real.log_nonneg (by have : 0 ≤ gateCost site^m*gateCost site^m := by positivity
                        linarith)
  have hp1 : 0 ≤ Real.log (1 + ((p^m:ℕ):ℝ)) :=
    Real.log_nonneg (by have : (0:ℝ) ≤ ((p^m:ℕ):ℝ) := Nat.cast_nonneg _
                        linarith)
  have hsp := norm_nonneg (spinDensity (cellSpin ((spin hS D).act v) m))
  refine ⟨Real.log (ratioMax hS D hc),
    8*Real.log (1 + gateCost site^m*gateCost site^m) + 4*Real.log (1 + ((p^m:ℕ):ℝ)),
    Real.log (1 + 4*‖spinDensity (cellSpin ((spin hS D).act v) m)‖),
    Real.log_nonneg ratioMax_large, by positivity, Real.log_nonneg (by linarith),
    fun Cs M k rr Wt => ?_⟩
  unfold Rows.sumBound
  have := wordSize_log (p := p) (m := m) hG hsp rr
  linarith

end Sums


/-- The largest value of `D_k = |1 - e^{-ik}|` on an interval of momenta. -/
def chordSup (k₀ ℓ : ℝ) : ℝ :=
  ⨆ k : Set.Icc (k₀ - ℓ/2) (k₀ + ℓ/2), ‖1 - Complex.exp (-(Complex.I * (k : ℝ)))‖

lemma chord_exp (k : ℝ) :
    Complex.exp (-(Complex.I * k)) = fourier 1 (((-k : ℝ)) : AddCircle (2*Real.pi)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

lemma chordSup_ge (k₀ : ℝ) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1) :
    ‖(k₀ : AddCircle (2*Real.pi))‖ + ℓ ≤ (3*Real.pi/2) * chordSup k₀ ℓ := by
  obtain ⟨k,hk,hσ⟩ := Joint.arc_witness k₀ hℓ0 hℓ
  have hc := Joint.chord_lower (((-k : ℝ)) : AddCircle (2*Real.pi))
  rw [← chord_exp, AddCircle.coe_neg, norm_neg] at hc
  have hb : BddAbove (Set.range fun k : Set.Icc (k₀ - ℓ/2) (k₀ + ℓ/2) =>
      ‖1 - Complex.exp (-(Complex.I * (k : ℝ)))‖) := by
    refine ⟨2, Set.forall_mem_range.mpr fun k => ?_⟩
    refine (norm_sub_le _ _).trans ?_
    have e : -(Complex.I * ((k:ℝ):ℂ)) = (((-(k:ℝ)):ℝ):ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  have hle : ‖1 - Complex.exp (-(Complex.I * k))‖ ≤ chordSup k₀ ℓ :=
    le_ciSup hb (⟨k,hk⟩ : Set.Icc (k₀ - ℓ/2) (k₀ + ℓ/2))
  have hπ := Real.pi_pos
  have h1 : ‖(k : AddCircle (2*Real.pi))‖ ≤ Real.pi/2 * chordSup k₀ ℓ := by
    have := mul_le_mul_of_nonneg_left (hc.trans hle) (by positivity : (0:ℝ) ≤ Real.pi/2)
    rw [← mul_assoc, show Real.pi/2*(2/Real.pi) = 1 by field_simp, one_mul] at this
    exact this
  linarith

section Site

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m]
  {c κ : Flows} {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} {T : Fusion.AtomTable}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

set_option maxHeartbeats 1000000 in
open SineSymbol Riemann Joint Joint.RowFamily HalfLine in
/-- The resolution of the time frequency at a site, with its rate: for a momentum
hat of half width at least `N^(-a)` and a cutoff scale at most `N`, the mean deviation of the
time frequency from its band approximation is bounded by `hψ` times
`σ² (1 + |J| M) (1 + log N)^14 + N^(-L)`. -/
theorem site_resolution_rate (hF : Canonical hS D F) (hT : F.spectrum T)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (C : Cutoff) (a L₀ : ℕ) :
    ∃ C₀ : ℝ, ∀ (A : Model g.equilibrium (X.family hv).operators ρ) (Dt : Transform ρ (cellCharge hS D hc g v))
      {N k₀ hψ M : ℝ}, 2 ≤ N → 1 ≤ hψ * N^a → hψ ≤ 1 → 2 ≤ M → Fusion.width site ≤ M → M ≤ N →
      Integrable (RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site κ
          (Rows.tiltWeight F T hc) ϑ.W 1 C M)
          ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => A.bump k₀ hψ w)) ∧
      (∫ w, |RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site κ
          (Rows.tiltWeight F T hc) ϑ.W 1 C M w|
          ∂(cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => A.bump k₀ hψ w)) ≤
        C₀ * hψ * ((‖(k₀ : AddCircle (2*Real.pi))‖ + hψ)^2 * (1 + ‖(ϑ.J : ℂ)‖ * M) *
          (1 + Real.log N)^14 + 1/N^L₀) := by
  obtain ⟨E₀,A₀,U₀,K₀,Cr,δr,Cs,J,Z,Cu,p,pu,hE₀,hA₀,hU₀,hK₀,hδr,hCr,hCs,hJ,hZ,hCu,hres⟩ :=
    site_resolution (ρ := ρ) hF hT ϑ X hv hR he C
  have hw := ϑ.law
  obtain ⟨A',hA'⟩ := RowSum.shape hw
  obtain ⟨U',hU',hband⟩ := hw.envelope C
  obtain ⟨rr₀,hrr,-⟩ := common_support (spinDensity (cellSpin ((spin hS D).act v) m)) (spinDensity (cellSpin ((spin hS D).act v) m))
  obtain ⟨Rr,G₁,G₂,hRr,hG₁,hG₂,hsplit⟩ := Rows.sumBound_split hS D hc v
  -- the constants
  have hjr : 0 < PhaseEnergy.jetRadius (Frequency.order κ 1 + 1) := by
    unfold PhaseEnergy.jetRadius; positivity
  have hjr1 : PhaseEnergy.jetRadius (Frequency.order κ 1 + 1) ≤ 1 := by
    unfold PhaseEnergy.jetRadius
    rw [div_le_one (by positivity)]
    have : (1:ℝ) ≤ 2^(Frequency.order κ 1 + 1) := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨h₀,hh₀def⟩ : ∃ h₀ : ℝ,
      h₀ = PhaseEnergy.jetRadius (Frequency.order κ 1 + 1) / (Frequency.order κ 1 + 1) := ⟨_,rfl⟩
  have ho0 : (0:ℝ) ≤ Frequency.order κ 1 := Nat.cast_nonneg _
  have hh₀ : 0 < h₀ := by rw [hh₀def]; positivity
  have hh₀1 : h₀ ≤ 1 := by
    rw [hh₀def, div_le_one (by positivity)]; linarith
  have hoh : (Frequency.order κ 1 : ℝ)*h₀ ≤ PhaseEnergy.jetRadius (Frequency.order κ 1 + 1) := by
    rw [hh₀def, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨Ck,hCk,hword⟩ := word_rate κ hh₀ hh₀1 d
  have hYsp : 0 ≤ max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ := le_max_of_le_left zero_le_one
  obtain ⟨CS,hCS,hsum⟩ := sum_rate (Cr := (rr₀:ℝ)+2) (CX := 12*d) (CZ := 5) hCs hRr hG₁ hG₂ hYsp
    hCk (by positivity) (by positivity) (by norm_num) (6*Frequency.order κ 1 + 11)
  obtain ⟨Cη,hCη,heta⟩ := eta_bounds hδr hCS (6*Frequency.order κ 1 + 11 + 12)
  obtain ⟨CW,hCW,haper⟩ := aperture_bounds hZ hCη p
  have hX₁ : 0 ≤ ∑ j ∈ κ.support, |κ j| * ((j+1:ℕ) * ((1 + PhaseEnergy.jetCost (j+1+1))/2)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (by have := PhaseEnergy.jetCost_nonneg (j+1+1); linarith))
  have hX₂ : 0 ≤ ∑ k ∈ Finset.range (Frequency.order κ 1 + 1), (k:ℝ) :=
    Finset.sum_nonneg fun k _ => Nat.cast_nonneg k
  obtain ⟨Cb,hCb,hsine⟩ := sine_rate (d := d) (CB := 1 + 8*Cu*12^pu) hX₁ hX₂ hU'.le hh₀.le
    (by positivity) pu 1
  have hJT := norm_nonneg (ϑ.J : ℂ)
  have hA'0 : 0 ≤ A' := hA'.nonneg
  set e := pu + 3 + 4 + a + L₀ with he_def
  have he1 : (1:ℝ) ≤ e := by rw [he_def]; push_cast; linarith
  set wm := waveMass g.equilibrium (cellCharge hS D hc g v) with hwm
  have hwm0 : 0 ≤ wm := waveMass_nonneg _ _
  have hlJ : 0 ≤ Real.log (256*J + 32*wm + 1) := Real.log_nonneg (by linarith)
  have hC₂ : 0 ≤ (κ.support.card:ℝ) * ∑ j ∈ κ.support, (κ j)^2 * PhaseEnergy.jetCost (j+1) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (PhaseEnergy.jetCost_nonneg _))
  have hCε : 0 ≤ (3*d*Real.pi*A'*(1+3*‖(ϑ.J : ℂ)‖))*(2*Real.sqrt (4*Cb+18) +
      Cr*(2 + Real.sqrt (4*Cb+18))) := by positivity
  obtain ⟨C₀,hC₀⟩ := rate_arith (d := d) (U₀ := U₀) (Jw := J) hE₀ hA₀ hK₀
    (mul_nonneg (abs_nonneg (κ 0)) (by positivity : (0:ℝ) ≤ Fusion.width site^4)) hJT
    hC₂ (mul_nonneg hCη (by linarith : (0:ℝ) ≤ e))
    (mul_nonneg hCW (by linarith : (0:ℝ) ≤ e))
    (by positivity : (0:ℝ) ≤ Real.log (256*J + 32*wm + 1) + CW*e + 3*e)
    (by positivity : (0:ℝ) ≤ 2*(CW*e) + 6*e + 1) hCε (pu+3) a L₀
  refine ⟨C₀,fun A Dt N k₀ hψ M hN hψN hψ1 hM hwidth hMN => ?_⟩
  -- the scale `s = N^e` and the parameters
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hN0 : (0:ℝ) < N := by linarith
  have hψ0 : 0 < hψ := by
    refine not_le.mp fun h0 => ?_
    have : hψ*N^a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
    linarith
  have hM1 : (1:ℝ) ≤ M := by linarith
  obtain ⟨s,hs⟩ : ∃ s : ℝ, s = N^e := ⟨_,rfl⟩
  have hs1 : 1 ≤ s := hs ▸ one_le_pow₀ hN1
  have hs0 : 0 < s := by linarith
  have hNs : N ≤ s := by
    rw [hs]
    calc N = N^1 := (pow_one N).symm
      _ ≤ N^e := pow_le_pow_right₀ hN1 (by omega)
  have hMs : M ≤ s := hMN.trans hNs
  have hψs : 1 ≤ hψ*s := by
    have : N^a ≤ s := by rw [hs]; exact pow_le_pow_right₀ hN1 (by omega)
    have := mul_le_mul_of_nonneg_left this hψ0.le
    linarith
  have hlogs : 1 + Real.log s ≤ e*(1 + Real.log N) := by
    rw [hs, Real.log_pow]
    have := Real.log_nonneg hN1
    linarith
  have hls0 := Real.log_nonneg hs1
  obtain ⟨δ,hδ⟩ : ∃ δ : ℝ, δ = 1/s^2 := ⟨_,rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; exact one_le_pow₀ hs1
  have hτv : δ⁻¹*δ = 1 := inv_mul_cancel₀ hδ0.ne'
  have hδs2 : δ*s^2 = 1 := by rw [hδ]; field_simp
  obtain ⟨h,hh⟩ : ∃ h : ℝ, h = h₀*δ^3 := ⟨_,rfl⟩
  obtain ⟨Δ,hΔ⟩ : ∃ Δ : ℝ, Δ = δ^4/(1+U') := ⟨_,rfl⟩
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
  have hLh1 : s^4 ≤ (Lh:ℝ) := by
    have : (δ^2)⁻¹ ≤ (Lh:ℝ) := hLh ▸ Nat.le_ceil _
    linarith
  have hLh2 : (Lh:ℝ) ≤ 2*s^4 := by
    have : (Lh:ℝ) ≤ (δ^2)⁻¹ + 1 := (hLh ▸ Nat.ceil_lt_add_one (by positivity)).le
    have : 1 ≤ s^4 := one_le_pow₀ hs1
    linarith
  have hU'1 : 0 < 1 + U' := by linarith
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhJ : (Frequency.order κ 1 : ℝ)*h ≤ PhaseEnergy.jetRadius (Frequency.order κ 1 + 1) := by
    have : h ≤ h₀ := by
      rw [hh]
      exact mul_le_of_le_one_right hh₀.le (pow_le_one₀ hδ0.le hδ1)
    have := mul_le_mul_of_nonneg_left this ho0
    linarith
  obtain ⟨hbM,-⟩ := hband M hM
  have hcell : ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
      |δ⁻¹ * cell (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) Δ K i k| ≤ 1 := by
    intro i _ k _
    have hcl := RowSum.cell_le hbM hM1 hΔ0 K k i
    rw [abs_mul, abs_of_pos (inv_pos.mpr hδ0)]
    have hU'0 : 0 ≤ U' := hU'.le
    have hq : U'/(1+U') ≤ 1 := by rw [div_le_one hU'1]; linarith
    have hδ3 : δ^3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    calc δ⁻¹ * |cell (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) Δ K i k| ≤ δ⁻¹*(U'*Δ) := by gcongr
      _ = (U'/(1+U'))*δ^3*(δ⁻¹*δ) := by rw [hΔ]; ring
      _ ≤ 1*1*1 := by rw [hτv]; gcongr
      _ = 1 := by ring
  -- the bound on the overlaps
  obtain ⟨S,hSdef⟩ : ∃ S : ℝ, S = Rows.sumBound (hS:=hS) (D:=D) (hc:=hc) (v:=v) Cs M
        (wordBound κ 1 h δ⁻¹ + (rowSupport d M).card * (2*K)) (rr₀ + Lh)
        (Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
            |cell (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) Δ K i k|) *
          max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ *
          ∑ n ∈ Finset.Icc (-(Lh:ℤ)) Lh,
            ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖) := ⟨_,rfl⟩
  have hWt0 : 0 ≤ Real.exp (δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
        |cell (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) Δ K i k|) *
      max 1 ‖spinDensity (cellSpin ((spin hS D).act v) m)‖ * ∑ n ∈ Finset.Icc (-(Lh:ℤ)) Lh,
        ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖ := by positivity
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact Rows.sumBound_nonneg (hS:=hS) (D:=D) (hc:=hc) (v:=v) hCs (by linarith) hWt0
  have hX0 : 0 ≤ δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
      |cell (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) Δ K i k| := by positivity
  have hcard : ((rowSupport d M).card : ℝ) ≤ d*(3*s) :=
    (RowSum.rowSupport_card (by linarith)).trans (by gcongr)
  have hXb : δ⁻¹ * ∑ i ∈ rowSupport d M, ∑ k ∈ Finset.range (2*K),
      |cell (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) Δ K i k| ≤ 12*d*s^11 := by
    refine (cell_sum_le hδ0 hcell).trans ?_
    calc ((rowSupport d M).card : ℝ)*(2*K) ≤ (d*(3*s))*(2*(2*s^10)) :=
          mul_le_mul hcard (by linarith) (by positivity) (by positivity)
      _ = 12*d*s^11 := by ring
  have hZ0 : 0 ≤ ∑ n ∈ Finset.Icc (-(Lh:ℤ)) Lh,
      ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖ := by positivity
  have hZb : ∑ n ∈ Finset.Icc (-(Lh:ℤ)) Lh,
      ‖(hatCoeff hψ n : ℂ) * conj (fourier n (k₀ : AddCircle (2*Real.pi)))‖ ≤ 5*s^5 := by
    refine (hat_sum_le hψ0 hψ1 k₀ Lh).trans ?_
    have hinv : 1/hψ ≤ s := by rw [div_le_iff₀ hψ0]; linarith
    have h4 : 1 ≤ s^4 := one_le_pow₀ hs1
    calc (2*(Lh:ℝ)+1)/hψ = (2*(Lh:ℝ)+1)*(1/hψ) := by ring
      _ ≤ (5*s^4)*s := by gcongr; linarith
      _ = 5*s^5 := by ring
  have hkk := hword hs1 hM1 hMs hKs
  rw [← hδ, ← hh] at hkk
  have hrr' : (((rr₀ + Lh : ℕ)) : ℝ) ≤ ((rr₀:ℝ)+2)*s^4 := by
    push_cast
    have h4 : 1 ≤ s^4 := one_le_pow₀ hs1
    have : (rr₀:ℝ) ≤ (rr₀:ℝ)*s^4 := le_mul_of_one_le_right (Nat.cast_nonneg _) h4
    linarith
  have hSb : S ≤ CS*s^(6*Frequency.order κ 1 + 11 + 12) := by
    rw [hSdef]
    refine (hsplit _ _ _ _ _).trans ?_
    refine (add_le_add le_rfl (log_exp_le hX0 hYsp hZ0)).trans ?_
    exact hsum hs1 hM1 hMs (Nat.cast_nonneg _) hkk (Nat.cast_nonneg _) hrr' hX0 hXb hZ0 hZb
  -- the aperture, the length and the number of dyadic scales
  obtain ⟨η,hηdef⟩ : ∃ η : ℝ, η = min δr 1/(4*s*(1+S)^2) := ⟨_,rfl⟩
  obtain ⟨hη0,hη1,hηδ,hηlog⟩ := heta hs1 hS0 hSb
  rw [← hηdef] at hη0 hη1 hηδ hηlog
  have hηs : η ≤ 1/s := hη1.trans (by rw [div_le_div_iff₀ (by positivity) hs0]; linarith)
  have hη4 : η ≤ 1/4 := hη1.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨W,hWdef⟩ : ∃ W : ℝ, W = Continuation.apertureCost Z p (3*M) (1-η) := ⟨_,rfl⟩
  obtain ⟨hW1,hWlog⟩ := haper hs1 hM1 hMs hη0 (by linarith) hηlog
  rw [← hWdef] at hW1 hWlog
  obtain ⟨L,hLdef⟩ : ∃ L : ℝ, L = (256*J + 32*wm + 1)*W*s^3 := ⟨_,rfl⟩
  have hs3 : 1 ≤ s^3 := one_le_pow₀ hs1
  have hWs : 1 ≤ W*s^3 := one_le_mul_of_one_le_of_one_le hW1 hs3
  obtain ⟨j,hjdef⟩ : ∃ j : ℕ, j = ⌈Real.logb 2 (W*s^3)⌉₊ := ⟨_,rfl⟩
  obtain ⟨hj2,hjlog⟩ := dyadic_bounds hWs
  rw [← hjdef] at hj2 hjlog
  -- the conditions of the resolution
  set σ := ‖(k₀ : AddCircle (2*Real.pi))‖ + hψ with hσ
  have hσψ : hψ ≤ σ := by have := norm_nonneg (k₀ : AddCircle (2*Real.pi)); linarith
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
  have hJ0 : 0 ≤ J := by linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    have : 1 ≤ 256*J + 32*wm + 1 := by linarith
    calc (1:ℝ) = 1*1*1 := by ring
      _ ≤ (256*J + 32*wm + 1)*W*s^3 := by gcongr
  have c3 : 256*J*s ≤ L := by
    rw [hLdef]
    have hs31 : s ≤ s^3 := by
      calc s = s^1 := (pow_one s).symm
        _ ≤ s^3 := pow_le_pow_right₀ hs1 (by norm_num)
    calc 256*J*s ≤ (256*J + 32*wm + 1)*1*s^3 := by
          rw [mul_one]
          exact mul_le_mul (by linarith) hs31 hs0.le (by positivity)
      _ ≤ (256*J + 32*wm + 1)*W*s^3 := by gcongr
  have hbase : W + 32*hψ*wm ≤ (256*J + 32*wm + 1)*W := by
    have h1 : hψ*wm ≤ wm*W := by
      calc hψ*wm ≤ 1*wm := by gcongr
        _ = wm*1 := by ring
        _ ≤ wm*W := by gcongr
    have h2 : 0 ≤ 256*J*W := by positivity
    linarith
  have c4 : W + 32*hψ*wm ≤ hψ*L := by
    rw [hLdef]
    have hs2 : 1 ≤ s^2 := one_le_pow₀ hs1
    calc W + 32*hψ*wm ≤ (256*J + 32*wm + 1)*W*1*1 := by rw [mul_one, mul_one]; exact hbase
      _ ≤ (256*J + 32*wm + 1)*W*(hψ*s)*s^2 := by gcongr
      _ = hψ*((256*J + 32*wm + 1)*W*s^3) := by ring
  have c5 : W + 32*hψ*wm ≤ hψ*σ^2*L := by
    rw [hLdef]
    calc W + 32*hψ*wm ≤ (256*J + 32*wm + 1)*W*1 := by rw [mul_one]; exact hbase
      _ ≤ (256*J + 32*wm + 1)*W*(hψ*σ^2*s^3) := by gcongr
      _ = hψ*σ^2*((256*J + 32*wm + 1)*W*s^3) := by ring
  have hcond : 1 - (1-η) ≤ δr/(1 + S)^2 := by rw [sub_sub_cancel]; exact hηδ
  rw [hSdef] at hcond
  obtain ⟨hint,hr⟩ := hres A Dt (k₀ := k₀) (hψ := hψ) (Tap := 1-η) (M := M) (r := s) (L := L) (Δ := Δ)
    (h := h) (δ := δ) (K := K) (Lh := Lh) (rr := rr₀) hψ0 hψ1 hM hwidth (by linarith) (by linarith) hs1
    c1 c2 c3 (by rw [← hWdef]; exact c4) (by rw [← hWdef]; exact c5) hh0 hhJ hΔ0 hδ0 hcell hrr
    hcond j
  obtain ⟨bnd,hbnd⟩ : ∃ b : ℝ, b = bound (cyclicLaw ρ (cellCharge hS D hc g v)) κ 1 (bandDensity (Rows.tiltWeight F T hc) ϑ.W 1 C M) M (Continuation.apertureCost Cu pu (3*M) (1/2)) Δ K h δ⁻¹ := ⟨_,rfl⟩
  obtain ⟨G,hGdef⟩ : ∃ G : ℝ, G = ∑ i ∈ rowSupport d M, ∫ x, |RowSum.g ϑ.W 1 i x * (1+|x|)| := ⟨_,rfl⟩
  rw [← hbnd, ← hGdef, ← hSdef, ← hWdef] at hr
  obtain ⟨V,hVdef⟩ : ∃ V : ℝ, V = 4 * bnd + 2 * (2 / (Real.pi * hψ) * ((4:ℝ)/((Lh:ℝ)+1)))^2 :=
    ⟨_,rfl⟩
  rw [← hVdef] at hr
  -- the weights
  have hG0 : 0 ≤ G := by
    rw [hGdef]; exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => abs_nonneg _
  have hGC : G ≤ (3*d*Real.pi*A'*(1+3*‖(ϑ.J : ℂ)‖))*N^2 := by
    rw [hGdef]
    refine (RowSum.weight_integral_le hA' hM1).trans ?_
    have hJM := mul_le_mul_of_nonneg_left hMN hJT
    have h1 : 1 + ‖(ϑ.J : ℂ)‖*(3*M) ≤ (1+3*‖(ϑ.J : ℂ)‖)*N := by linarith
    calc (d:ℝ)*(3*M)*(Real.pi*(A'*(1+‖(ϑ.J : ℂ)‖*(3*M))))
        ≤ d*(3*N)*(Real.pi*(A'*((1+3*‖(ϑ.J : ℂ)‖)*N))) := by gcongr
      _ = (3*d*Real.pi*A'*(1+3*‖(ϑ.J : ℂ)‖))*N^2 := by ring
  -- the error of the sine symbol
  have := cyclicLaw_probability ρ _ he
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
  have hb := RowSum.bound_le (μ := cyclicLaw ρ (cellCharge hS D hc g v)) (c := κ) (t := δ⁻¹) (τ := δ⁻¹) hbM hM1
    hU'.le hB1 hh0.le hΔ0 hKΔ (le_of_eq (abs_of_pos (inv_pos.mpr hδ0)))
  have hsb := hsine hN1 hM1 hMN hδ0 hδ1 hB1 hBC hτv hh hΔ hK1 hK2
  have hbnd' : bnd ≤ Cb*N^(pu+1)*δ := by rw [hbnd]; exact hb.trans hsb
  have hden : 3*s ≤ Real.pi*hψ*((Lh:ℝ)+1) := by
    have hπ3 := Real.pi_gt_three
    have hs31 : s ≤ s^3 := by
      calc s = s^1 := (pow_one s).symm
        _ ≤ s^3 := pow_le_pow_right₀ hs1 (by norm_num)
    calc 3*s ≤ 3*s^3 := by gcongr
      _ ≤ 3*((hψ*s)*s^3) := by
          have := mul_le_mul_of_nonneg_right hψs (by positivity : (0:ℝ) ≤ s^3)
          linarith
      _ = 3*hψ*s^4 := by ring
      _ ≤ Real.pi*hψ*((Lh:ℝ)+1) := by gcongr; linarith
  have hx : 2 / (Real.pi * hψ) * ((4:ℝ)/((Lh:ℝ)+1)) ≤ 3/s := by
    have e : 2 / (Real.pi * hψ) * ((4:ℝ)/((Lh:ℝ)+1)) = 8/(Real.pi*hψ*((Lh:ℝ)+1)) := by
      rw [div_mul_div_comm]; ring
    rw [e, div_le_div_iff₀ (by positivity) hs0]
    linarith
  have hx0 : 0 ≤ 2 / (Real.pi * hψ) * ((4:ℝ)/((Lh:ℝ)+1)) := by positivity
  have hVC : V ≤ (4*Cb+18)*N^(2*(pu+1))/s^2 := by
    rw [hVdef]
    have hx2 := pow_le_pow_left₀ hx0 hx 2
    have hNq : N^(pu+1) ≤ N^(2*(pu+1)) := pow_le_pow_right₀ hN1 (by omega)
    have hNq1 : 1 ≤ N^(2*(pu+1)) := one_le_pow₀ hN1
    calc 4 * bnd + 2 * (2 / (Real.pi * hψ) * ((4:ℝ)/((Lh:ℝ)+1)))^2
        ≤ 4*(Cb*N^(pu+1)*δ) + 2*(3/s)^2 := by gcongr
      _ = (4*Cb*N^(pu+1) + 18)/s^2 := by rw [hδ]; field_simp; ring
      _ ≤ (4*Cb*N^(2*(pu+1)) + 18*N^(2*(pu+1)))/s^2 := by gcongr; linarith
      _ = (4*Cb+18)*N^(2*(pu+1))/s^2 := by ring
  have hXY : (1+S)^2*(1-(1-η)) ≤ 1/s := by
    rw [sub_sub_cancel, hηdef]
    have e : (1+S)^2*(min δr 1/(4*s*(1+S)^2)) = min δr 1/(4*s) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) hs0]
    have := mul_le_mul_of_nonneg_right (min_le_right δr 1) hs0.le
    linarith
  have hε := eps_le (q := pu+1) (V := V) (X := (1+S)^2) (Y := 1-(1-η)) hG0 hGC hVC hCr
    (sq_nonneg _) (by rw [sub_sub_cancel]; exact hη0.le) hXY hN1 hs1
    (by positivity : (0:ℝ) ≤ 4*Cb+18)
  rw [show pu + 1 + 2 = pu + 3 by ring] at hε
  have hε0 : 0 ≤ G * (2 * Real.sqrt V + Cr * (2 + Real.sqrt V) * (1+S)^2 * (1-(1-η))) :=
    mul_nonneg hG0 (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (by rw [sub_sub_cancel]; exact hη0.le)))
  -- the logarithmic sizes
  have hℓ1 : 1 ≤ 1 + Real.log N := by have := Real.log_nonneg hN1; linarith
  have hlη : -Real.log (1-(1-η)) ≤ Cη*e*(1 + Real.log N) := by
    rw [sub_sub_cancel]
    calc -Real.log η ≤ Cη*(1 + Real.log s) := hηlog
      _ ≤ Cη*(e*(1 + Real.log N)) := by gcongr
      _ = Cη*e*(1 + Real.log N) := by ring
  have hlW : Real.log W ≤ CW*e*(1 + Real.log N) := by
    calc Real.log W ≤ CW*(1 + Real.log s) := hWlog
      _ ≤ CW*(e*(1 + Real.log N)) := by gcongr
      _ = CW*e*(1 + Real.log N) := by ring
  have hlL : Real.log L ≤ (Real.log (256*J + 32*wm + 1) + CW*e + 3*e)*(1 + Real.log N) := by
    rw [hLdef, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    have h1 : Real.log (256*J + 32*wm + 1) ≤ Real.log (256*J + 32*wm + 1)*(1 + Real.log N) :=
      le_mul_of_one_le_right hlJ hℓ1
    push_cast
    linarith
  have hjC : (j:ℝ) ≤ (2*(CW*e) + 6*e + 1)*(1 + Real.log N) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hjlog
    push_cast at hjlog
    linarith
  -- the price
  have hP : (κ.support.card:ℝ) * ∑ j ∈ κ.support, (κ j)^2 * (PhaseEnergy.jetCost (j+1) * W) =
      ((κ.support.card:ℝ) * ∑ j ∈ κ.support, (κ j)^2 * PhaseEnergy.jetCost (j+1)) * W := by
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hP0 : 0 ≤ (κ.support.card:ℝ) * ∑ j ∈ κ.support, (κ j)^2 * (PhaseEnergy.jetCost (j+1) * W) := by
    rw [hP]; positivity
  have hPC : (κ.support.card:ℝ) * ∑ j ∈ κ.support, (κ j)^2 * (PhaseEnergy.jetCost (j+1) * W) ≤
      ((κ.support.card:ℝ) * ∑ j ∈ κ.support, (κ j)^2 * PhaseEnergy.jetCost (j+1)) * W := hP.le
  have hμle := withDensity_le_self (μ := cyclicLaw ρ (cellCharge hS D hc g v))
    (ψ := fun w => (A.bump k₀ hψ w : ℝ≥0∞)) fun w => by exact_mod_cast A.bump_le_one hψ0 w
  let : IsFiniteMeasure ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity (fun w => (A.bump k₀ hψ w : ℝ≥0∞))) :=
    isFiniteMeasure_of_le _ hμle
  have hμ' : ((cyclicLaw ρ (cellCharge hS D hc g v)).withDensity
      (fun w => (A.bump k₀ hψ w : ℝ≥0∞))).real Set.univ ≤ 1 := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) (hμle Set.univ)
    rw [measureReal_def]
    refine h1.trans ?_
    simp
  have hw4 (x : ℝ) : |κ 0| * (x*Fusion.width site^4) = |κ 0| * Fusion.width site^4 * (x*1) := by ring
  refine ⟨hint,hr.trans ((RowSum.price_le hμ' hM1 hA₀ hE₀ hK₀ (by linarith) (by linarith) hW1 hL1
    hU₀.le hδ0 hε0).trans ?_)⟩
  rw [hw4, hδ]
  exact hC₀ hN1 hs hψ0 hψN hσ0 hM1 hMN (by linarith) (by rw [sub_sub_cancel]; exact hη0)
    (by rw [sub_sub_cancel]; exact hηs) hlη hW1 hlW hL1 hlL hj2 hjC hε0 hε hP0 hPC


set_option maxHeartbeats 400000 in
open Joint Joint.RowFamily in
/-- The resolution of the time frequency at a site, in momentum intervals: for an
interval of momenta of length `ℓ` between `N^(-a)` and one, about `k₀`, and a cutoff scale at
most `N`, the mean of the deviation of the time frequency from its band approximation over the
interval is bounded by `D_I² (1 + |J| M) (1 + log N)^14 + N^(-L)`, up to a constant factor.
Here `D_I` is the largest value of `|1 - e^(-ik)|` on the interval, `J` is the time factor and
the mean is the integral over the event that the momentum lies in the interval, divided by `ℓ`. -/
theorem interval_resolution (hF : Canonical hS D F) (hT : F.spectrum T)
    (ϑ : TimeWeight F T hc κ)
    (X : FamilyRows hS D F hc g v) (hv : v ≠ 0)
    (hR : DoubleRows.Separated (registers F) S v)
    (he : ‖cellCharge hS D hc g v‖ = 1) (C : Cutoff) (a L₀ : ℕ) :
    ∃ C₀ : ℝ, ∀ (A : Model g.equilibrium (X.family hv).operators ρ) (Dt : Transform ρ (cellCharge hS D hc g v))
      {N k₀ ℓ M : ℝ}, 2 ≤ N → 1 ≤ ℓ * N^a → ℓ ≤ 1 → 2 ≤ M → Fusion.width site ≤ M → M ≤ N →
      IntegrableOn (RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site κ
          (Rows.tiltWeight F T hc) ϑ.W 1 C M) (A.interval k₀ ℓ) (cyclicLaw ρ (cellCharge hS D hc g v)) ∧
      (∫ w in A.interval k₀ ℓ, |RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site κ
          (Rows.tiltWeight F T hc) ϑ.W 1 C M w| ∂(cyclicLaw ρ (cellCharge hS D hc g v))) / ℓ ≤
        C₀ * (chordSup k₀ ℓ ^ 2 * (1 + ‖(ϑ.J : ℂ)‖ * M) * (1 + Real.log N)^14 + 1/N^L₀) := by
  obtain ⟨C₀,hC⟩ := site_resolution_rate (ρ := ρ) hF hT ϑ X hv hR he C a L₀
  refine ⟨2 * max C₀ 0 * (3*Real.pi^2), fun A Dt N k₀ ℓ M hN hℓN hℓ1 hM hwidth hMN => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hℓ0 : 0 < ℓ := by
    refine not_le.mp fun h0 => ?_
    have : ℓ * N^a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
    linarith
  obtain ⟨hint,hb⟩ := hC A Dt (k₀ := k₀) hN hℓN hℓ1 hM hwidth hMN
  refine ⟨A.interval_integrable hℓ0 hint, ?_⟩
  have hi := A.interval_integral_le (k₀ := k₀) hℓ0 (fun w => abs_nonneg _) hint.abs
  obtain ⟨Q,hQ⟩ : ∃ Q : ℝ, Q = (1 + ‖(ϑ.J : ℂ)‖ * M) * (1 + Real.log N)^14 := ⟨_,rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    have : 0 ≤ Real.log N := Real.log_nonneg hN1
    have : 0 ≤ ‖(ϑ.J : ℂ)‖ * M := mul_nonneg (norm_nonneg _) (by linarith)
    positivity
  obtain ⟨σ,hσ⟩ : ∃ σ : ℝ, σ = ‖(k₀ : AddCircle (2*Real.pi))‖ + ℓ := ⟨_,rfl⟩
  obtain ⟨DI,hD⟩ : ∃ DI : ℝ, DI = chordSup k₀ ℓ := ⟨_,rfl⟩
  have hσD : σ ≤ (3*Real.pi/2) * DI := by rw [hσ, hD]; exact chordSup_ge k₀ hℓ0 hℓ1
  have hσ0 : 0 ≤ σ := by rw [hσ]; have := norm_nonneg (k₀ : AddCircle (2*Real.pi)); linarith
  have hσ2 : σ^2 ≤ (3*Real.pi^2) * DI^2 := by
    have := pow_le_pow_left₀ hσ0 hσD 2
    have hD2 : 0 ≤ DI^2 := sq_nonneg DI
    nlinarith [Real.pi_pos]
  have hNL : 0 ≤ 1/N^L₀ := by positivity
  have hX0 : 0 ≤ σ^2 * Q + 1/N^L₀ := by positivity
  rw [← hσ] at hb
  rw [mul_assoc (σ^2), ← hQ] at hb
  rw [← hD, mul_assoc (DI^2), ← hQ]
  have h1 : (∫ w in A.interval k₀ ℓ, |RowSum.deviation (fun j => (RowFamily.extend A Dt j).F) site κ
          (Rows.tiltWeight F T hc) ϑ.W 1 C M w| ∂(cyclicLaw ρ (cellCharge hS D hc g v))) ≤
      2 * (max C₀ 0 * ℓ * (σ^2 * Q + 1/N^L₀)) := by
    refine hi.trans (mul_le_mul_of_nonneg_left (hb.trans ?_) (by norm_num))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ0.le) hX0
  have h2 : σ^2 * Q + 1/N^L₀ ≤ (3*Real.pi^2) * (DI^2 * Q + 1/N^L₀) := by
    have hπ : (1:ℝ) ≤ 3*Real.pi^2 := by nlinarith [Real.pi_gt_three]
    have := mul_le_mul_of_nonneg_right hσ2 hQ0
    have := mul_le_mul_of_nonneg_right hπ hNL
    nlinarith
  rw [div_le_iff₀ hℓ0]
  refine h1.trans ?_
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 hℓ0.le)
  nlinarith

end Site

end Kpz.ThermalPressure.Kernel
