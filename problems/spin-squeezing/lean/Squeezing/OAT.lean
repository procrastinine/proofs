module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# A power-law squeezing witness for the exact one-axis-twisting moment formulas

Write `N = n + 2`, `s = sin μ`, `c = cos μ`, and `g = (N-1)s`.
`raw` is the closed formula for 4 Var(J_y - g J_z) / N, while `contrast`
is the formula for (2 ⟨J_x⟩ / N)^2. The file derives the one- and two-site
Pauli trace factors directly by summing the OAT computational-basis phases.

`scalable` chooses a real angle and gives a witness for every N ≥ 4.
Because its denominator is positive, the final cross-multiplied inequality
states that the Wineland parameter for the exhibited axis is ≤ 24 / √N.
-/

noncomputable section

namespace Squeezing.OAT

/-- Uniformly average an observable of twice the bath magnetization over
    the two signs of every independent spin of the input coherent state. -/
def bathAverage : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f, x => f x
  | n+1, f, x => (bathAverage n f (x+1) + bathAverage n f (x-1))/2

/-- Product of the conjugate bra phase and the ket phase for exp(-i μ J_z²).
    The integers represented by a,b,x are twice their magnetizations. -/
def phase (μ a b x : ℂ) : ℂ :=
  Complex.exp ((μ/4 * ((a+x)^2 - (b+x)^2)) * Complex.I)

/-- Phase multiplying a computational-basis amplitude of the coherent input.
    Here m is twice the J_z eigenvalue and μ is the dimensionless time. -/
def ketPhase (μ m : ℝ) : ℂ :=
  Complex.exp (-((μ*m^2/4 : ℝ) : ℂ)*Complex.I)

theorem phase_from_ket (μ a b x : ℝ) :
    (starRingEnd ℂ) (ketPhase μ (a+x)) * ketPhase μ (b+x) = phase μ a b x := by
  simp only [ketPhase, phase, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- All computational-basis strings of the traced-out spins, in binary order. -/
def bathWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (bathWords n).map (true :: ·) ++ (bathWords n).map (false :: ·)

def bathCharge : List Bool → ℂ
  | [] => 0
  | b :: w => (if b then 1 else -1) + bathCharge w

theorem bathAverage_words (n : ℕ) (f : ℂ → ℂ) (x : ℂ) :
    bathAverage n f x =
      ((bathWords n).map (fun w => f (x + bathCharge w))).sum / 2^n := by
  induction n generalizing x with
  | zero => simp [bathAverage, bathWords, bathCharge]
  | succ n ih =>
    rw [bathAverage, ih, ih]
    simp only [bathWords, List.map_append, List.map_map, List.sum_append,
      Function.comp_def, bathCharge, ite_true, Bool.false_eq_true, ite_false]
    simp only [← add_assoc, sub_eq_add_neg]
    rw [pow_succ]
    ring

/-- Trace out any number of spins of the coherent input after OAT.
    Divide by 2^k to obtain the matrix-entry weight for a k-site observable. -/
theorem trace_environment (n : ℕ) (μ a b x : ℂ) :
    bathAverage n (phase μ a b) x =
       phase μ a b x * Complex.cos (μ*(a-b)/2)^n := by
  induction n generalizing x with
  | zero => simp [bathAverage]
  | succ n ih =>
    rw [bathAverage, ih, ih, pow_succ, Complex.cos]
    have hp : phase μ a b (x+1) = phase μ a b x *
        Complex.exp ((μ*(a-b)/2)*Complex.I) := by
      rw [phase, phase, ← Complex.exp_add]
      congr 1
      ring
    have hm : phase μ a b (x-1) = phase μ a b x *
        Complex.exp ((-(μ*(a-b)/2))*Complex.I) := by
      rw [phase, phase, ← Complex.exp_add]
      congr 1
      ring
    rw [hp, hm]
    ring

def entry (n : ℕ) (μ a b : ℂ) : ℂ := bathAverage n (phase μ a b) 0

private theorem entry_closed (n : ℕ) (μ a b : ℂ) :
    entry n μ a b = Complex.exp ((μ/4*(a^2-b^2))*Complex.I) *
      Complex.cos (μ*(a-b)/2)^n := by
  simp [entry, trace_environment, phase]

/-- Local Pauli expectations written as the one- or two-site trace in the
    computational basis. The factor 1/2 or 1/4 is from the coherent input. -/
def oneX (n : ℕ) (μ : ℂ) : ℂ :=
  (entry n μ 1 (-1) + entry n μ (-1) 1)/2

def twoYY (n : ℕ) (μ : ℂ) : ℂ :=
  (2*entry n μ 0 0 - entry n μ 2 (-2) - entry n μ (-2) 2)/4

def twoYZ (n : ℕ) (μ : ℂ) : ℂ :=
  Complex.I * (entry n μ 0 2 + entry n μ 0 (-2) -
    entry n μ 2 0 - entry n μ (-2) 0)/4

/-- Pauli matrices in the computational basis, true denoting spin up. -/
def sign (b : Bool) : ℂ := if b then 1 else -1
def X (i j : Bool) : ℂ := if i = j then 0 else 1
def Y (i j : Bool) : ℂ := if i = j then 0 else -Complex.I * sign i
def Z (i j : Bool) : ℂ := if i = j then sign i else 0

/-- Single-site/two-site operator traces against the OAT reduced state. -/
def oneTrace (n : ℕ) (μ : ℂ) (A : Bool → Bool → ℂ) : ℂ :=
  (∑ i : Bool, ∑ j : Bool, A i j * entry n μ (sign i) (sign j))/2

def twoTrace (n : ℕ) (μ : ℂ) (A B : Bool → Bool → ℂ) : ℂ :=
  (∑ i : Bool, ∑ j : Bool, ∑ k : Bool, ∑ l : Bool,
    A i j * B k l * entry n μ (sign i + sign k) (sign j + sign l))/4

theorem trace_X (n : ℕ) (μ : ℂ) : oneTrace n μ X = oneX n μ := by
  simp [oneTrace, X, sign, oneX]

theorem trace_YY (n : ℕ) (μ : ℂ) : twoTrace n μ Y Y = twoYY n μ := by
  norm_num [twoTrace, Fintype.sum_bool, Y, sign, twoYY, Complex.I_mul_I]
  ring

theorem trace_YZ (n : ℕ) (μ : ℂ) : twoTrace n μ Y Z = twoYZ n μ := by
  norm_num [twoTrace, Fintype.sum_bool, Y, Z, sign, twoYZ]
  ring

theorem trace_ZY (n : ℕ) (μ : ℂ) : twoTrace n μ Z Y = twoYZ n μ := by
  norm_num [twoTrace, Fintype.sum_bool, Y, Z, sign, twoYZ]
  ring

theorem trace_ZZ (n : ℕ) (μ : ℂ) : twoTrace n μ Z Z = 0 := by
  norm_num [twoTrace, Fintype.sum_bool, Z, sign, entry_closed]

theorem trace_Z (n : ℕ) (μ : ℂ) : oneTrace n μ Z = 0 := by
  simp [oneTrace, Z, sign, entry_closed]

theorem trace_Y (n : ℕ) (μ : ℂ) : oneTrace n μ Y = 0 := by
  simp only [oneTrace, Fintype.sum_bool, Y, sign, entry_closed]
  norm_num
  ring_nf
  simp

/-- Unnormalized readout P=σ_y−gσ_z and its single-site matrix square. -/
def readout (g : ℂ) (i j : Bool) : ℂ := Y i j - g*Z i j
def readoutSq (g : ℂ) (i j : Bool) : ℂ := ∑ k : Bool, readout g i k * readout g k j

theorem readout_square (g : ℂ) (i j : Bool) :
    readoutSq g i j = if i=j then 1+g^2 else 0 := by
  cases i <;> cases j <;>
    norm_num [readoutSq, readout, Fintype.sum_bool, Y, Z, sign, Complex.I_mul_I] <;> ring

theorem readout_mean (n : ℕ) (μ g : ℂ) : oneTrace n μ (readout g) = 0 := by
  calc oneTrace n μ (readout g) = oneTrace n μ Y - g*oneTrace n μ Z := by
         simp only [oneTrace, Fintype.sum_bool, readout]
         ring
       _ = 0 := by rw [trace_Y, trace_Z]; ring

theorem readout_same (n : ℕ) (μ g : ℂ) : oneTrace n μ (readoutSq g) = 1+g^2 := by
  simp [oneTrace, readout_square, entry_closed]; ring

theorem readout_distinct (n : ℕ) (μ g : ℂ) :
    twoTrace n μ (readout g) (readout g) = twoYY n μ - 2*g*twoYZ n μ := by
  calc twoTrace n μ (readout g) (readout g) =
        twoTrace n μ Y Y - g*twoTrace n μ Y Z -
          g*twoTrace n μ Z Y + g^2*twoTrace n μ Z Z := by
            simp only [twoTrace, Fintype.sum_bool, readout]
            ring
       _ = _ := by rw [trace_YY, trace_YZ, trace_ZY, trace_ZZ]; ring

theorem oneX_exact (n : ℕ) (μ : ℂ) : oneX n μ = Complex.cos μ ^ n := by
  simp only [oneX, entry_closed]
  ring_nf
  simp [Complex.cos_neg]
  ring

theorem twoYY_exact (n : ℕ) (μ : ℂ) :
    twoYY n μ = (1 - Complex.cos (2*μ)^n)/2 := by
  simp only [twoYY, entry_closed]
  ring_nf
  simp [Complex.cos_neg, mul_comm]
  ring

theorem twoYZ_exact (n : ℕ) (μ : ℂ) :
    twoYZ n μ = Complex.sin μ * Complex.cos μ^n := by
  simp only [twoYZ, entry_closed, Complex.sin]
  ring_nf
  simp [Complex.cos_neg]
  ring

/-- Bernoulli's bound in the form used for both OAT moments. -/
theorem power_loss (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x^n ≤ (n : ℝ) * (1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hp : x^n ≤ 1 := pow_le_one₀ hx h1
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h1)]

def particles (n : ℕ) : ℝ := (n : ℝ) + 2
def gain (n : ℕ) (s : ℝ) : ℝ := ((n : ℝ) + 1) * s
def raw (n : ℕ) (s c : ℝ) : ℝ :=
  1 + ((n : ℝ) + 1) / 2 * (1 - (1 - 2*s^2)^n)
    - 2*(gain n s)^2 * c^n + (gain n s)^2
def contrast (n : ℕ) (s : ℝ) : ℝ := (1-s^2)^(n+1)
def denominator (n : ℕ) (s : ℝ) : ℝ := (1 + (gain n s)^2) * contrast n s

/-- The N diagonal site terms of each collective variance contribute 1
    after normalization by 4/N. Each site has N-1 distinct partners. -/
def pauliRaw (n : ℕ) (μ : ℝ) : ℝ :=
  let g := gain n (Real.sin μ)
  1 + ((n:ℝ)+1)*(twoYY n μ).re -
    2*g*((n:ℝ)+1)*(twoYZ n μ).re + g^2

theorem pauli_raw_eq (n : ℕ) (μ : ℝ) :
    pauliRaw n μ = raw n (Real.sin μ) (Real.cos μ) := by
  have hyy : twoYY n μ = (((1 - Real.cos (2*μ)^n)/2 : ℝ) : ℂ) := by
    rw [twoYY_exact]
    push_cast; rfl
  have hyz : twoYZ n μ = ((Real.sin μ * Real.cos μ^n : ℝ) : ℂ) := by
    rw [twoYZ_exact]
    push_cast; rfl
  have hdouble : Real.cos (2*μ) = 1 - 2*Real.sin μ^2 := by
    rw [Real.cos_two_mul', Real.cos_sq']
    ring
  dsimp only [pauliRaw, raw]
  rw [hyy, hyz, Complex.ofReal_re, Complex.ofReal_re, hdouble]
  simp only [gain]
  ring

theorem pauli_contrast_eq (n : ℕ) (μ : ℝ) :
    ((oneX (n+1) μ).re)^2 = contrast n (Real.sin μ) := by
  rw [oneX_exact, ← Complex.ofReal_cos, ← Complex.ofReal_pow, Complex.ofReal_re]
  dsimp [contrast]
  rw [← Real.cos_sq' μ, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Sum the diagonal and distinct-site contributions to a collective second moment. -/
theorem sum_site_pairs (k : ℕ) (d o : ℝ) :
    (∑ i : Fin (k+1), ∑ j : Fin (k+1), if i = j then d else o) =
      ((k:ℝ)+1) * (d + (k:ℝ)*o) := by
  classical
  have h (i : Fin (k+1)) :
      (∑ j : Fin (k+1), if i=j then d else o) = d + (k:ℝ)*o := by
    have split (j : Fin (k+1)) :
        (if i=j then d else o) = o + (if i=j then d-o else 0) := by
      by_cases h : i=j <;> simp [h]
    simp_rw [split]
    simp [Finset.sum_add_distrib]; ring
  simp_rw [h]
  simp
  ring

/-- Normalized 4 Var(J_y-g J_z)/N expressed as an explicit sum over all
    pairs. P=σ_y−gσ_z has P²=(1+g²)I at equal sites. On distinct sites the
    exchange symmetry gives equal yz and zy moments; zz averages to zero
    because all computational-basis probabilities stay equal. -/
def collectiveRaw (n : ℕ) (μ : ℝ) : ℝ :=
  let g := gain n (Real.sin μ)
  (∑ i : Fin ((n+1)+1), ∑ j : Fin ((n+1)+1),
    if i = j then (oneTrace (n+1) μ (readoutSq g)).re
    else (twoTrace n μ (readout g) (readout g)).re) / particles n
    - particles n * (oneTrace (n+1) μ (readout g)).re^2

theorem collective_raw_eq (n : ℕ) (μ : ℝ) :
    collectiveRaw n μ = raw n (Real.sin μ) (Real.cos μ) := by
  rw [← pauli_raw_eq]
  dsimp only [collectiveRaw, pauliRaw]
  simp only [readout_same, readout_distinct, readout_mean, Complex.zero_re,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
  rw [sum_site_pairs]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.sub_re, Complex.re_ofReal_mul]
  dsimp [particles]
  push_cast
  have hp : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp
  ring

theorem raw_bound (n : ℕ) (s c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hsc : c^2 = 1-s^2) (hsmall : 2*s^2 ≤ 1) :
    raw n s c ≤ 1 + 2*(particles n)^3*s^4 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hA := power_loss n (1-2*s^2) (by linarith) (by nlinarith [sq_nonneg s])
  have hC := power_loss n c hc0 hc1
  have hdrop : 1-c ≤ s^2 := by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1)]
  have hCn : 1 - c^n ≤ (n : ℝ)*s^2 := hC.trans (mul_le_mul_of_nonneg_left hdrop hn)
  have hv : ((n : ℝ)+1)/2 * (1 - (1 - 2*s^2)^n) ≤ (gain n s)^2 := by
    have hh := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ ((n : ℝ)+1)/2)
    dsimp [gain]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity) (sq_nonneg s)]
  have hres := mul_le_mul_of_nonneg_left hCn (by positivity : 0 ≤ 2*(gain n s)^2)
  have hdiff : ((n : ℝ) + 1)^2 * (n : ℝ) ≤ (particles n)^3 := by
    dsimp [particles]
    nlinarith [sq_nonneg (n : ℝ)]
  have hlast := mul_le_mul_of_nonneg_right hdiff (by positivity : 0 ≤ 2*s^4)
  dsimp [raw, gain] at *
  nlinarith

theorem contrast_bound (n : ℕ) (s : ℝ) (hs : s^2 ≤ 1) :
    1 - particles n*s^2 ≤ contrast n s := by
  have h := power_loss (n+1) (1-s^2) (by linarith) (by nlinarith [sq_nonneg s])
  push_cast at h
  dsimp [contrast, particles]
  nlinarith [sq_nonneg s]

/-- Pick s=q⁻³ where q⁴=N. The error bound uses no Taylor remainders. -/
theorem witness (n : ℕ) (q : ℝ) (hq : 0 < q) (hq2 : 2 ≤ q^2)
    (hsize : particles n = q^4) :
    let s := 1/q^3
    let c := Real.sqrt (1 - s^2)
    1/2 ≤ contrast n s ∧ 0 < denominator n s ∧ q^2 * raw n s c ≤ 24 * denominator n s := by
  let s := 1/q^3
  let c := Real.sqrt (1 - s^2)
  change 1/2 ≤ contrast n s ∧ 0 < denominator n s ∧ q^2 * raw n s c ≤ 24 * denominator n s
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hqne := ne_of_gt hq
  have hs2 : particles n*s^2 = 1/q^2 := by
    rw [hsize]; dsimp [s]; field_simp
  have hs4 : (particles n)^3*s^4 = 1 := by
    rw [hsize]; dsimp [s]; field_simp
  have hns' : particles n*s = q := by
    rw [hsize]; dsimp [s]; field_simp
  have hsmallN : particles n*s^2 ≤ 1/2 := by
    rw [hs2]; apply (div_le_iff₀ (by positivity : 0 < q^2)).2; linarith
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hsmall : 2*s^2 ≤ 1 := by
    dsimp [particles] at hsmallN
    nlinarith [mul_nonneg hn (sq_nonneg s)]
  have hsc0 : 0 ≤ 1-s^2 := by nlinarith [sq_nonneg s]
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcsq : c^2 = 1-s^2 := Real.sq_sqrt hsc0
  have hc1 : c ≤ 1 := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) h, sq_nonneg s]
  have hr := raw_bound n s c hc0 hc1 hcsq hsmall
  rw [show 2*(particles n)^3*s^4 = 2 by nlinarith [hs4]] at hr
  have hcon := contrast_bound n s (by linarith)
  have hcon2 : 1/2 ≤ contrast n s := by linarith
  have hg : q/2 ≤ gain n s := by
    dsimp [gain, particles] at *
    nlinarith [mul_nonneg hn hs0.le]
  have hg2 := mul_self_le_mul_self (by positivity : 0 ≤ q/2) hg
  have hden : q^2/8 ≤ denominator n s := by
    dsimp [denominator]
    have hmul := mul_le_mul_of_nonneg_left hcon2 (by positivity : 0 ≤ 1+(gain n s)^2)
    nlinarith
  refine ⟨hcon2, ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity) hden
  · have h := mul_le_mul_of_nonneg_left hr (sq_nonneg q)
    nlinarith

/-- An angle and transverse squeezing witness at every N=n+2≥4. -/
theorem scalable (n : ℕ) (hn : 2 ≤ n) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ Real.pi/2 ∧
      particles n * μ ≤ Real.pi/2 * Real.sqrt (Real.sqrt (particles n)) ∧
      1/2 ≤ contrast n (Real.sin μ) ∧ 0 < denominator n (Real.sin μ) ∧
      Real.sqrt (particles n) * raw n (Real.sin μ) (Real.cos μ)
        ≤ 24 * denominator n (Real.sin μ) := by
  let N := particles n
  have hN : 4 ≤ N := by
    dsimp [N, particles]
    exact_mod_cast (show 4 ≤ n+2 by omega)
  have hN0 : 0 ≤ N := by linarith
  let q := Real.sqrt (Real.sqrt N)
  have hq : 0 < q := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hqs : q^2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsq : (Real.sqrt N)^2 = N := Real.sq_sqrt hN0
  have hsize : particles n = q^4 := by
    change N = q^4
    calc N = (q^2)^2 := by rw [hqs, hsq]
         _ = q^4 := by ring
  have hq2 : 2 ≤ q^2 := by
    by_contra! h
    have hh := mul_self_lt_mul_self (sq_nonneg q) h
    nlinarith [show q^4 = N from hsize.symm]
  let s := 1/q^3
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hq1 : 1 ≤ q := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self hq.le h]
  have hs1 : s ≤ 1 := by
    dsimp [s]
    apply (div_le_iff₀ (by positivity : 0 < q^3)).2
    simpa using! (one_le_pow₀ hq1 : 1 ≤ q^3)
  have hcos : Real.cos (Real.arcsin s) = Real.sqrt (1-s^2) :=
    Real.cos_arcsin _
  have hangle0 := Real.arcsin_nonneg.mpr hs
  have hangle1 := Real.arcsin_le_pi_div_two s
  have hsin := Real.sin_arcsin (by linarith : -1 ≤ s) hs1
  have hangle : Real.arcsin s ≤ Real.pi/2*s := by
    have h := Real.mul_le_sin hangle0 hangle1
    rw [hsin] at h
    have hscaled := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    have hcancel : Real.pi * (2 / Real.pi * Real.arcsin s) = 2 * Real.arcsin s := by
      field_simp [Real.pi_ne_zero]
    nlinarith
  have hns : N*s = q := by
    change particles n * s = q
    rw [hsize]; dsimp [s]; field_simp
  have htime : N * Real.arcsin s ≤ Real.pi/2*q := by
    calc N * Real.arcsin s ≤ N*(Real.pi/2*s) := mul_le_mul_of_nonneg_left hangle hN0
         _ = Real.pi/2*(N*s) := by ring
         _ = _ := by rw [hns]
  refine ⟨Real.arcsin s, hangle0, hangle1, htime, ?_⟩
  rw [Real.sin_arcsin (by linarith : -1 ≤ s) hs1, hcos, ← hqs]
  exact witness n q hq hq2 hsize

/-- Dimensionless Wineland parameter for the explicit normalized axis
    (Y − g Z)/sqrt(1+g²), with the mean spin along X. -/
def witnessXiSq (n : ℕ) (μ : ℝ) : ℝ :=
  collectiveRaw n μ / ((1 + (gain n (Real.sin μ))^2) * (oneTrace (n+1) μ X).re^2)

theorem scalable_with_contrast (n : ℕ) (hn : 2 ≤ n) :
    ∃ μ : ℝ, 0 ≤ μ ∧
      particles n * μ ≤ Real.pi/2 * Real.sqrt (Real.sqrt (particles n)) ∧
      1/2 ≤ (oneTrace (n+1) μ X).re^2 ∧
      witnessXiSq n μ ≤ 24 / Real.sqrt (particles n) := by
  obtain ⟨μ, h0, _, ht, hc, hd, hξ⟩ := scalable n hn
  have hN : 0 < particles n := by dsimp [particles]; positivity
  have hsN := Real.sqrt_pos.2 hN
  refine ⟨μ, h0, ht, ?_, ?_⟩
  · rwa [trace_X, pauli_contrast_eq]
  · dsimp only [witnessXiSq]
    rw [collective_raw_eq, trace_X, pauli_contrast_eq]
    change raw n (Real.sin μ) (Real.cos μ) / denominator n (Real.sin μ) ≤ _
    apply (div_le_div_iff₀ hd hsN).2
    nlinarith

theorem scalable_from_spins (n : ℕ) (hn : 2 ≤ n) :
    ∃ μ : ℝ, 0 ≤ μ ∧
      particles n * μ ≤ Real.pi/2 * Real.sqrt (Real.sqrt (particles n)) ∧
      0 < (oneTrace (n+1) μ X).re^2 ∧
      witnessXiSq n μ ≤ 24 / Real.sqrt (particles n) := by
  obtain ⟨μ, h0, ht, hc, hξ⟩ := scalable_with_contrast n hn
  exact ⟨μ, h0, ht, lt_of_lt_of_le (by norm_num) hc, hξ⟩

/-! ## Collective easy-plane ferromagnet on the complete graph -/

/-- The off-site XY pair operator (X⊗X+Y⊗Y)/2 exchanges opposite bits. -/
theorem xy_pair_entry (a b c d : Bool) :
    (X a c*X b d + Y a c*Y b d)/2 =
      if a≠b ∧ a=d ∧ b=c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [X, Y, sign, Complex.I_mul_I]

/-- The computational-basis action of −(J_x²+J_y²). A is the set of up spins.
    The diagonal term is −N/2, and all unordered opposite-spin pairs exchange. -/
def xyAction {N : ℕ} (ψ : Finset (Fin N) → ℂ) (A : Finset (Fin N)) : ℂ :=
  -((N:ℂ)/2*ψ A + ∑ i ∈ A, ∑ j ∈ Aᶜ, ψ (insert j (A.erase i)))

/-- Every amplitude depending only on the number of up spins sees diagonal
    energy m²−j(j+1) for m=k−N/2 and j=N/2. No spin-wave approximation. -/
theorem xy_symmetric_sector {N : ℕ} (v : ℕ → ℂ) (A : Finset (Fin N)) :
    xyAction (fun B => v B.card) A =
      (((A.card:ℂ) - (N:ℂ)/2)^2 - ((N:ℂ)/2)*((N:ℂ)/2+1)) * v A.card := by
  have hrow : ∀ i ∈ A, ∀ j ∈ Aᶜ, (insert j (A.erase i)).card = A.card := by
    intro i hi j hj
    have hj' : j ∉ A := Finset.mem_compl.mp hj
    have hj'' : j ∉ A.erase i := fun h => hj' (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hj'', Finset.card_erase_of_mem hi]
    have h := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hsum : (∑ i ∈ A, ∑ j ∈ Aᶜ, v (insert j (A.erase i)).card) =
      ∑ i ∈ A, ∑ j ∈ Aᶜ, v A.card := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hrow i hi j hj]
  have hcard : (A.card : ℂ) + (Aᶜ.card : ℂ) = (N:ℂ) := by
    exact_mod_cast (show A.card + Aᶜ.card = N by simp)
  dsimp only [xyAction]
  rw [hsum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  linear_combination -((A.card : ℂ)*v A.card)*hcard

/-- The symmetric-sector XY evolution is the OAT evolution times a phase
    independent of magnetization. The label k is the number of up spins. -/
theorem xy_phase_factor (μ : ℝ) (N k : ℕ) :
    Complex.exp (-((μ*(((k:ℝ)-(N:ℝ)/2)^2 - (N:ℝ)/2*((N:ℝ)/2+1)) : ℝ) : ℂ)*Complex.I) =
      Complex.exp (((μ*((N:ℝ)/2)*((N:ℝ)/2+1) : ℝ) : ℂ)*Complex.I) *
        ketPhase μ (2*(k:ℝ)-N) := by
  rw [ketPhase, ← Complex.exp_add]
  push_cast
  congr 1
  ring

end Squeezing.OAT
