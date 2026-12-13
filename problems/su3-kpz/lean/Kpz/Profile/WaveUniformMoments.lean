module

public import Kpz.Profile.WaveUniformMix
public import Kpz.Profile.WaveUniformPrices

/-!
# Moments of the signed differences of centred steps

Two pairs of centred steps allow up to eight segments. The drift depends
on the even moments of the signed step sizes. The first three moments
are retained explicitly and the remaining series is estimated by the
eighth power of the product of the step and the disk radius.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d n H R M x b : ℝ}

namespace Angular

structure Weights where
  m : ℕ
  k : ℕ
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ

def Weights.valid (w : Weights) : Prop :=
  w.m + w.k ∈ Icc 1 4 ∧ w.a ∈ Ioc 0 2 ∧ w.b ∈ Ioc 0 2 ∧ w.c ∈ Ioc 0 2 ∧ w.e ∈ Ioc 0 2

def Weights.mass (w : Weights) : ℝ :=
  w.m*(1/w.a+1/w.b) + w.k*(1/w.c+1/w.e)

def Weights.moment (w : Weights) (j : ℕ) : ℝ :=
  w.m*((w.a^2)^j-(w.b^2)^j) + w.k*((w.c^2)^j-(w.e^2)^j)

def Weights.first (r : ℝ) : Weights := ⟨1,0,1,r,1,1⟩
def Weights.second : Weights := ⟨1,1,1,√2,√3,√2⟩
def Weights.third (r : ℝ) : Weights := ⟨3,1,1,√2,√3,r⟩

def Weights.combination (w : Weights) (D : Cut Ω) (b H x : ℝ) : Ω → ℂ :=
  (Clock.centre D b (H*w.a) x / Clock.centre D b (H*w.b) x)^w.m *
  (Clock.centre D b (H*w.c) x / Clock.centre D b (H*w.e) x)^w.k

def Weights.drift (w : Weights) (t : ℝ) : ℝ :=
  0.53*|w.moment 1| * t^2 + 0.32*|w.moment 2| * t^4 +
    0.101*|w.moment 3| * t^6 + 100*t^8

/-- The angular growth estimate for a product of up to eight segments.
The mass fixes how many blocks may be needed. The parameter M is an
upper bound on that number. -/
def Law (D : Cut Ω) (n : ℝ) : Prop :=
  ∀ H R M b x, 0 < H → H ≤ 1/10^9 → 1000 ≤ R → H*R ≤ 1/500 →
    M ≤ n/100 → x ∈ Icc (0:ℝ) 5 → ∀ w : Weights, w.valid →
    21*R^2/H*w.mass ≤ M →
    lpNorm (1-w.combination D b H x) 2 D.ν ≤
      1.275*(log M+16)/R + R^2*w.drift (H*R)

lemma two : √2 ∈ Icc (1:ℝ) 2 :=
  ⟨Real.one_le_sqrt.mpr (by norm_num),Real.sqrt_le_iff.mpr (by norm_num)⟩

lemma three : √3 ∈ Icc (1:ℝ) 2 :=
  ⟨Real.one_le_sqrt.mpr (by norm_num),Real.sqrt_le_iff.mpr (by norm_num)⟩

variable {r t : ℝ}

lemma Weights.first_valid (hr : r ∈ Ioc (0:ℝ) 2) : (first r).valid := by
  norm_num [first,valid,hr.1,hr.2]

lemma Weights.first_mass (hr : r ∈ Ioc (0:ℝ) 1) : (first r).mass ≤ 2/r := by
  norm_num [mass,first]
  rw [div_eq_mul_inv]
  have hu := one_div_le_one_div_of_le hr.1 hr.2
  simp only [one_div,inv_one] at hu
  linarith only [hu]

lemma Weights.first_mass_sqrt : (first (√2)).mass ≤ 2 := by
  norm_num [mass,first]
  have h := two.1
  have hh := one_div_le_one_div_of_le zero_lt_one h
  simp only [one_div,inv_one] at hh
  linarith only [hh]

lemma Weights.second_valid : second.valid := by
  norm_num [second,valid,two.2,three.2]

lemma Weights.second_mass : second.mass ≤ 4 := by
  norm_num [mass,second]
  have hh := one_div_le_one_div_of_le zero_lt_one two.1
  have ht := one_div_le_one_div_of_le zero_lt_one three.1
  simp only [one_div,inv_one] at hh ht
  linarith only [hh,ht]

lemma Weights.third_valid (hr : r ∈ Ioc (0:ℝ) 1) : (third r).valid := by
  have hu : r ≤ 2 := by linarith only [hr.2]
  norm_num [third,valid,two.2,three.2,hr.1,hu]

lemma Weights.third_mass (hr : r ∈ Ioc (0:ℝ) (1/10)) : (third r).mass ≤ 2/r := by
  norm_num [mass,third]
  have hh := one_div_le_one_div_of_le zero_lt_one two.1
  have ht := one_div_le_one_div_of_le zero_lt_one three.1
  have hu := one_div_le_one_div_of_le hr.1 hr.2
  simp only [one_div,inv_one] at hh ht hu
  rw [div_eq_mul_inv]
  norm_num at hu
  linarith only [hh,ht,hu]

private lemma up {a b : ℕ} (ht : t ∈ Icc (0:ℝ) (1/500)) (hab : a+2 ≤ b) :
    t^b ≤ (1/500:ℝ)^2*t^a := by
  refine (pow_le_pow_of_le_one ht.1 (by linarith only [ht.2]) hab).trans ?_
  rw [pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _) (pow_nonneg ht.1 a)

lemma Weights.first_drift (hr₂ : r^2 ≤ 2)
    (ht : t ∈ Icc (0:ℝ) (1/500)) : (first r).drift t ≤ 0.55*t^2 := by
  have hb (j : ℕ) : |(first r).moment j| ≤ 2^j := by
    have h := pow_le_pow_left₀ (sq_nonneg r) hr₂ j
    have hp := pow_nonneg (sq_nonneg r) j
    have hq := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)
    simp only [moment,first,Nat.cast_one,Nat.cast_zero,zero_mul,one_mul,add_zero,one_pow]
    rw [abs_le]
    constructor <;> linarith only [h,hp,hq]
  have ha : |(first r).moment 1| ≤ 1 := by
    norm_num [moment,first,abs_le]
    constructor <;> linarith only [hr₂,sq_nonneg r]
  unfold drift
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg t),
    mul_le_mul_of_nonneg_right (hb 2) (pow_nonneg ht.1 (4:ℕ)),
    mul_le_mul_of_nonneg_right (hb 3) (pow_nonneg ht.1 (6:ℕ)),
    up (a:=2) (b:=4) ht (by decide), up (a:=2) (b:=6) ht (by decide),
    up (a:=2) (b:=8) ht (by decide),sq_nonneg t]

lemma Weights.second_drift (ht : t ∈ Icc (0:ℝ) (1/500)) : second.drift t ≤ 0.7*t^4 := by
  norm_num [drift,moment,second,Real.sq_sqrt]
  linarith only [up (a:=4) (b:=6) ht (by decide),up (a:=4) (b:=8) ht (by decide),
    pow_nonneg ht.1 (4:ℕ)]

lemma Weights.third_drift (hh : r^2 ≤ t^4/100)
    (ht : t ∈ Icc (0:ℝ) (1/500)) : (third r).drift t ≤ 0.7*t^6 := by
  have hp : t ≤ 1 := by linarith only [ht.2]
  have ht' := pow_le_one₀ ht.1 hp (n:=4)
  have hr' : r^2 ≤ 1 := by linarith only [hh,ht']
  have he (j : ℕ) (hj : 1 ≤ j) : (r^2)^j ≤ t^4/100 :=
    (pow_le_pow_of_le_one (sq_nonneg _) hr' hj).trans (by simpa)
  have h₁ : |(third r).moment 1| ≤ t^4/100 := by
    norm_num [moment,third,Real.sq_sqrt,abs_le]
    constructor <;> linarith only [hh,sq_nonneg r]
  have h₂ : |(third r).moment 2| ≤ t^4/100 := by
    have hj := he 2 (by decide)
    norm_num [moment,third,Real.sq_sqrt,abs_le]
    constructor <;> linarith only [hj,sq_nonneg (r^2),pow_nonneg ht.1 (4:ℕ)]
  have h₃ : |(third r).moment 3| ≤ 6 := by
    have hj := he 3 (by decide)
    norm_num [moment,third,Real.sq_sqrt,abs_le]
    constructor <;> linarith only [hj,ht',pow_nonneg (sq_nonneg r) (3:ℕ)]
  unfold drift
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg t),
    mul_le_mul_of_nonneg_right h₂ (pow_nonneg ht.1 (4:ℕ)),
    mul_le_mul_of_nonneg_right h₃ (pow_nonneg ht.1 (6:ℕ)),
    up (a:=6) (b:=8) ht (by decide),pow_nonneg ht.1 (6:ℕ)]

end Angular

end Kpz.Profile.UniformColour.Certificate
