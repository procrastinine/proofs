import Kpz.Transport.MomentumEarly
import Kpz.Transport.MomentumCharge
import Kpz.Transport.ClockConsequences

/-! Common constants in the two-sided spectral and relaxation estimates. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Transport

open Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d]

/-- The manuscript's current-mass coefficient relative to the common constant. -/
def sharpPrime (d : ℕ) (C : ℝ) : ℝ := (csharp d/C)^2

/-- The cubic frequency cutoff multiplying the three-halves frequency scale. -/
def sharpCutoff (d : ℕ) (C : ℝ) : ℝ := (4*((d:ℝ)+1)*sqrt 2*C)^3

theorem sharp_window_iff {C k L : ℝ} (hC : 0 ≤ C) :
    Window d C k L ↔ sharpCutoff d C*(Dk k)^((3:ℝ)/2)*exp (3*C*Phi L) < exp (-L) :=
  window_iff d hC

/-- All the two-sided estimates with one value of the constant.
For frequency bounds the frequency radius is `exp (-L)` and for time
bounds the observation time is `exp L`. -/
structure SharpEstimates (d : ℕ) [NeZero d] (C L₀ : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) : Prop where
  current : ∀ k L : ℝ, 1 ≤ L → Window d C k L →
    sharpPrime d C*exp (-(2/3)*L-2*C*Phi L) ≤ psi (Ik q k) (exp (-L)) ∧
    psi (Ik q k) (exp (-L)) ≤ C*exp (-(2/3)*L+C*Phi L)
  charge : ∀ k L : ℝ, L₀ ≤ L → Window d C k L →
    (sharpPrime d C/(2*C))^3*Dk k^2*exp (4/3*L-9*C*Phi L) ≤ (Sk q k).real {ω | exp (-L) ≤ |ω|} ∧
    (Sk q k).real {ω | exp (-L) ≤ |ω|} ≤ C*Dk k^2*exp (4/3*L+C*Phi L)
  second : ∀ t : ℝ, exp 1 ≤ t →
    11/12*sharpPrime d C*t^((4:ℝ)/3)*exp (-2*C*Phi (log t)) ≤ clockMoment q t ∧
    clockMoment q t ≤ 2*C*t^((4:ℝ)/3)*exp (C*Phi (log t))
  departure : ∀ k L : ℝ, 1 ≤ L → Window d C k L →
    (11/24*sharpPrime d C*Dk k^2*exp (4/3*L-2*C*Phi L) ≤ Kpz.Transport.departure q k (exp L) ∧
      Kpz.Transport.departure q k (exp L) ≤ C*Dk k^2*exp (4/3*L+C*Phi L)) ∧
    (1+log 2 ≤ L →
      11/48*2^(-(4:ℝ)/3)*sharpPrime d C*Dk k^2*exp (4/3*L-2*C*Phi L) ≤ averageDeparture q k (exp L) ∧
      averageDeparture q k (exp L) ≤ C*Dk k^2*exp (4/3*L+C*Phi L))

/-- The exact coefficients in the current, charge, second-moment, instantaneous
and average bounds can be chosen simultaneously, uniformly in the charge. -/
theorem momentum_sharp_estimates (hd : 2 ≤ d) :
    ∃ C L₀ : ℝ, 1 ≤ C ∧ 1 ≤ L₀ ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ,
      qᴴ = q → q ≠ 0 → trace q = 0 → SharpEstimates d C L₀ q := by
  obtain ⟨a,A,ha,hA,_,hcur⟩ := momentum_current_two_sided hd
  obtain ⟨b,B,L₀,hb,hB,hL₀,hchg⟩ := momentum_charge_two_sided hd
  obtain ⟨e,f,E,he,hf,hE,hdep⟩ := momentum_early_relaxation hd
  obtain ⟨x,X,hx,hX,hsecond⟩ := Kpz.Main.second_moment_lower hd
  obtain ⟨Y,hY,hupper⟩ := Kpz.Main.second_moment hd
  let m := min 1 (min a (min b (min e (min f x))))
  have hm : 0 < m := by dsimp [m]; positivity
  have ma : m ≤ a := by dsimp [m]; grind
  have mb : m ≤ b := by dsimp [m]; grind
  have me : m ≤ e := by dsimp [m]; grind
  have mf : m ≤ f := by dsimp [m]; grind
  have mx : m ≤ x := by dsimp [m]; grind
  have m1 : m ≤ 1 := min_le_left .. 
  let C := max A (max B (max E (max X (max Y (csharp d/m)))))
  have hAC : A ≤ C := le_max_left .. 
  have hBC : B ≤ C := by dsimp [C]; grind
  have hEC : E ≤ C := by dsimp [C]; grind
  have hXC : X ≤ C := by dsimp [C]; grind
  have hYC : Y ≤ C := by dsimp [C]; grind
  have hCs : csharp d/m ≤ C := by dsimp [C]; grind
  have hC := hA.trans hAC
  have hCp : 0 < C := zero_lt_one.trans_le hC
  let p := sharpPrime d C
  have hs := csharp_pos d
  have hdiv : csharp d/C ≤ m := (div_le_iff₀ hCp).mpr (by linarith [(div_le_iff₀ hm).mp hCs])
  have hp : 0 ≤ p := sq_nonneg _
  have hpm : p ≤ m := by
    dsimp [p,sharpPrime]
    nlinarith [mul_nonneg (div_nonneg hs.le hCp.le) (show 0 ≤ 1-csharp d/C by linarith)]
  have hp₀ : p/(2*C) ≤ p := div_le_self hp (by linarith)
  have hp₁ : p/(2*C) ≤ 1 := hp₀.trans (hpm.trans m1)
  have hp₃ : (p/(2*C))^3 ≤ b := by
    have hpn : 0 ≤ p/(2*C) := by positivity
    calc _ ≤ (p/(2*C))^1 := pow_le_pow_of_le_one hpn hp₁ (by decide)
         _ ≤ b := by rw [pow_one]; exact hp₀.trans (hpm.trans mb)
  have he' : 11/24*p ≤ e := by linarith
  have hx' : 11/12*p ≤ x := by linarith
  have hf' : 11/48*2^(-(4:ℝ)/3)*p ≤ f := by
    have hpow : (2:ℝ)^(-(4:ℝ)/3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hpow hp]
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro q hH h0 htr
  constructor
  · intro k L hL hw
    have hΦ := Phi_nonneg L
    obtain ⟨lo,hi⟩ := hcur q hH h0 htr k L hL (window_antitone (by linarith) hAC hw)
    constructor
    · apply le_trans _ lo
      gcongr <;> exact hpm.trans ma
    · apply hi.trans
      gcongr
  · intro k L hL hw
    have hΦ := Phi_nonneg L
    obtain ⟨lo,hi⟩ := hchg q hH h0 htr k L hL (window_antitone (by linarith) hBC hw)
    constructor
    · apply le_trans _ lo
      gcongr
    · apply hi.trans
      gcongr
  · intro t ht
    have ht₀ := (exp_pos 1).trans_le ht
    have hΦ := Phi_nonneg (log t)
    constructor
    · apply le_trans _ (hsecond q hH h0 htr t ht)
      gcongr <;> linarith
    · apply (hupper q hH h0 htr t ht).trans
      gcongr <;> linarith
  · intro k L hL hw
    have hΦ := Phi_nonneg L
    obtain ⟨⟨lo,hi⟩,av⟩ := hdep q hH h0 htr k L hL (window_antitone (by linarith) hEC hw)
    constructor
    · constructor
      · apply le_trans _ lo; gcongr
      · apply hi.trans; gcongr
    · intro hL'; obtain ⟨al,au⟩ := av hL'
      constructor
      · apply le_trans _ al; gcongr
      · apply au.trans; gcongr

end Kpz.Transport

