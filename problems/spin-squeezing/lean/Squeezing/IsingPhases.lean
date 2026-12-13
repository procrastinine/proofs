module

public import Squeezing.IsingWalsh

@[expose] public section

/-!
# Fourier coefficients of a single rotating spin
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}


open Complex (I)

structure Angles (N : ℕ) where
  K : Fin N → Fin N → ℝ
  diag : ∀ i, K i i = 0
  symm : ∀ i j, K i j = K j i
  field : Fin N → ℝ

def phase (x : ℝ) : ℂ := Complex.exp (x * I)

theorem phase_trig (x : ℝ) :
    phase x = (Real.cos x : ℂ) + Real.sin x * I := by
  rw [phase,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

theorem phase_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    phase (∑ i, f i) = ∏ i, phase (f i) := by
  simp only [phase,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase,Complex.norm_exp]

def factor (x : ℝ) (i : Fin N) (S : Finset (Fin N)) (c : Bool) :=
  ((bias 0 c : ℂ) * (if i ∈ S then (sgn c : ℂ) else 1)) * phase (x*sgn c)

theorem sum_factor (x : ℝ) (i : Fin N) (S : Finset (Fin N)) :
    ∑ c, factor x i S c =
      (if i ∈ S then I else 1) * ((if i ∈ S then Real.sin x else Real.cos x : ℝ) : ℂ) := by
  by_cases h : i ∈ S <;> simp [factor,h,bias,sgn,phase_trig] <;> ring

def trig (f : Fin N → ℝ) (S : Finset (Fin N)) :=
  ∏ j, if j ∈ S then Real.sin (f j) else Real.cos (f j)

theorem characteristic (x : ℝ) (f : Fin N → ℝ) (S : Finset (Fin N)) :
    ∑ b : Config N, ((law 0 b * char S b : ℝ):ℂ) *
      phase (x + ∑ j, f j * sign j b) = phase x * I^S.card * trig f S := by
  have h (c : Config N) : ((law 0 c * char S c : ℝ):ℂ) *
      phase (x + ∑ j, f j * sign j c) = phase x * ∏ j, factor (f j) j S (c j) := by
    simp only [law,char_prod,sign,phase_add,phase_sum,Complex.ofReal_mul,Complex.ofReal_prod,
      factor,Finset.prod_mul_distrib,apply_ite Complex.ofReal,Complex.ofReal_one]
    ring
  simp only [h,←Finset.mul_sum]
  rw [←Fintype.prod_sum (fun j => factor (f j) j S)]
  simp only [sum_factor,Finset.prod_mul_distrib,trig,Complex.ofReal_prod,←mul_assoc]
  have he : (∏ j, if j ∈ S then I else 1) = I ^ S.card := by
    rw [←Finset.prod_filter,show Finset.univ.filter (· ∈ S) = S by ext; simp,Finset.prod_const]
  rw [he]

namespace Angles
variable (d : Angles N)

def angle (i : Fin N) (b : Config N) := d.field i + ∑ j, d.K i j * sign j b
def sine (i : Fin N) (b : Config N) := Real.sin (d.angle i b)
def cosine (i : Fin N) (b : Config N) := Real.cos (d.angle i b)
def localX (i : Fin N) := Real.cos (d.field i) * ∏ j, Real.cos (d.K i j)
def slope (i j : Fin N) := Real.cos (d.field j) * trig (d.K j) {i}

theorem cosine_coeff (i : Fin N) (S : Finset (Fin N)) :
    coeff S (d.cosine i) = (phase (d.field i) * I^S.card).re * trig (d.K i) S := by
  have h := congrArg Complex.re (characteristic (d.field i) (d.K i) S)
  rw [Complex.re_sum,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re] at h
  refine Eq.trans ?_ h
  unfold coeff average
  apply Finset.sum_congr rfl
  intro b _
  rw [Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,phase_trig]
  simp [-Complex.ofReal_sin,-Complex.ofReal_cos,cosine,angle,mul_assoc]

theorem sine_coeff (i : Fin N) (S : Finset (Fin N)) :
    coeff S (d.sine i) = (phase (d.field i) * I^S.card).im * trig (d.K i) S := by
  have h := congrArg Complex.im (characteristic (d.field i) (d.K i) S)
  rw [Complex.im_sum,Complex.mul_im,Complex.ofReal_im,mul_zero,zero_add,Complex.ofReal_re] at h
  refine Eq.trans ?_ h
  unfold coeff average
  apply Finset.sum_congr rfl
  intro b _
  rw [Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,phase_trig]
  simp [-Complex.ofReal_sin,-Complex.ofReal_cos,sine,angle,mul_assoc]

theorem expectation (i : Fin N) : average (law 0) (d.cosine i) = d.localX i := by
  rw [←coeff_empty,d.cosine_coeff]
  simp [-Complex.ofReal_sin,-Complex.ofReal_cos,phase_trig,trig,localX]

theorem response (i j : Fin N) : coeff {i} (d.sine j) = d.slope i j := by
  rw [d.sine_coeff]
  simp [-Complex.ofReal_sin,-Complex.ofReal_cos,phase_trig,slope]

theorem third (j : Fin N) (h : S.card=3) :
    coeff S (d.sine j) = -(Real.cos (d.field j)) * trig (d.K j) S := by
  rw [d.sine_coeff,h,show I^3 = -I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  simp [-Complex.ofReal_sin,-Complex.ofReal_cos,phase_trig]

end Angles

end Squeezing.Ising
