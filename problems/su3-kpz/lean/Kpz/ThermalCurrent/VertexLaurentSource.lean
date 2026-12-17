import Kpz.ThermalCurrent.VertexLaurentErase
import Kpz.ThermalRegister.CurrentDirection
import Kpz.ThermalRegister.CurrentQuadratic

/-!
# The fresh fluctuations of a quadratic register

The generators divided by the width have uniformly bounded norm.
Their tracial covariance is scalar, and the assumed lower variance
gives a fixed leading gap at any nonzero Casimir eigenvalue.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

open Kpz.ThermalRegister
open Quadratic

variable {τ ε : Scale I} {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {t : I} {ι : Type} [Fintype ι] [DecidableEq ι]

structure Source (V : Rep G (Fin d)) (β : I → Type)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (h : ℝ) where
  s : I → ℕ
  pos : ∀ t, 1 ≤ s t
  gate : ∀ t, Quadratic V (β t) (s t) h

namespace Source

variable (P : Source V β h) (τ : Scale I)

def speed (t : I) := (τ.value t)⁻¹ * P.s t

lemma pos_real (t : I) : 0 < (P.s t : ℝ) := by exact_mod_cast P.pos t

lemma speed_pos (t : I) : 0 < P.speed τ t :=
  mul_pos (inv_pos.mpr (τ.pos t)) (P.pos_real t)

lemma speed_ge (t : I) : (P.s t:ℝ) ≤ P.speed τ t :=
  le_mul_of_one_le_left (P.pos_real t).le (one_le_inv₀ (τ.pos t) |>.mpr (τ.small t))

lemma ratio (t : I) : (P.s t:ℝ) / P.speed τ t = τ.value t := by
  have h₁ := τ.pos t
  have h₂ := P.pos_real t
  unfold speed
  field_simp

def spin (a : Fin N) : Family β := fun t => (P.gate t).T a

def fresh (a : Fin N) : Family β :=
  fun t => (-Complex.I * τ.z t) • (P.gate t).letter false a

def variance (t : I) := Response.variance (P.gate t) / (P.s t:ℝ)^2

def mu (t : I) : ℂ := -((τ.value t)^2 * P.variance t / 2 : ℝ)

lemma spin_herm (a : Fin N) : dagger (P.spin a) = P.spin a :=
  funext fun t => (P.gate t).hermT a

lemma fresh_mean (a : Fin N) : mean (P.fresh τ a) = 0 := by
  ext1 t
  simp only [mean,fresh,Quadratic.letter,Bool.false_eq_true,ite_false,ntr_smul,spin_trace,
    mul_zero,Pi.zero_apply]

lemma letter_pair (t : I) (a b : Fin N) :
    ntr ((P.gate t).letter false a * (P.gate t).letter false b) =
      if a=b then (P.variance t : ℂ) else 0 := by
  simp only [Quadratic.letter,Bool.false_eq_true,ite_false,smul_mul_smul_comm,ntr_smul,
    Response.trace_orth,variance]
  split
  · push_cast
    rw [← sq,inv_pow,div_eq_mul_inv,mul_comm]
  rw [mul_zero]

lemma fresh_pair (a b : Fin N) :
    mean (P.fresh τ a * P.fresh τ b) =
      if a = b then P.mu τ + P.mu τ else 0 := by
  ext1 t
  simp only [mean,Pi.mul_apply,fresh,smul_mul_smul_comm,ntr_smul,P.letter_pair]
  split
  · rw [Pi.add_apply,mu,Scale.z,← sq,mul_pow,neg_sq,Complex.I_sq]
    push_cast
    ring
  rw [mul_zero,Pi.zero_apply]

lemma fresh_skew (a : Fin N) : dagger (P.fresh τ a) = -P.fresh τ a := by
  ext1 t
  simp only [dagger,fresh,Scale.z,Quadratic.letter,Bool.false_eq_true,ite_false,Pi.neg_apply,
    conjTranspose_neg,conjTranspose_smul,Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,
    neg_neg,map_inv₀,map_natCast,(P.gate t).hermT,neg_mul,neg_smul]

def generatorCost (V : Rep G (Fin d)) (h : ℝ) := ‖V.T‖ / V.cT * size h

variable [NeZero d]

lemma fresh_size (hv : 0 < V.cT) (hh : 0 < h) (a : Fin N) : Bound τ 1 (P.fresh τ a) := by
  have := size_pos hh
  refine ⟨generatorCost V h,by unfold generatorCost; positivity,fun t => ?_⟩
  rw [fresh,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,Scale.z,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (τ.pos t),pow_one,mul_comm]
  exact mul_le_mul_of_nonneg_right ((P.gate t).norm_letter hv (P.pos t) _ _) (τ.pos t).le

def noise (hv : 0 < V.cT) (hh : 0 < h) : Noise τ β N where
  F := P.fresh τ
  μ := P.mu τ
  size := P.fresh_size τ hv hh
  center := P.fresh_mean τ
  covariance := P.fresh_pair τ
  skew := P.fresh_skew τ
  real t := by rw [mu,map_neg,Complex.conj_ofReal]

lemma variance_nonneg (t : I) : 0 ≤ P.variance t :=
  div_nonneg (Response.variance_nonneg _) (sq_nonneg _)

lemma variance_upper (hN : 0 < N) (hv : 0 < V.cT) (t : I) :
    P.variance t ≤ generatorCost V h ^ 2 := by
  let a : Fin N := ⟨0,hN⟩
  have hx := P.letter_pair t a a
  rw [ite_eq_left rfl] at hx
  let Z := (P.gate t).letter false a
  have hu : ‖ntr (Z*Z)‖ ≤ ‖Z*Z‖ := by
    rw [ntr,mul_comm,← div_eq_mul_inv]
    exact Kpz.Experiment.norm_trace_div_card_le _
  have hm : ‖Z‖ ≤ generatorCost V h := (P.gate t).norm_letter hv (P.pos t) false a
  have he : ‖ntr (Z*Z)‖ = P.variance t := by
    rw [show ntr (Z*Z) = _ from hx,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (P.variance_nonneg t)]
  rw [← he]
  exact hu.trans ((norm_mul_le ..).trans (by rw [← sq]; gcongr))

lemma gap (hN : 0 < N) (hv : 0 < V.cT)
    (hm : (P.s t:ℝ)^2 ≤ 2*N*Response.variance (P.gate t))
    {χ : ℝ} (hχ : 0 < χ)
    (hs : τ.value t * (generatorCost V h^2 * χ) ≤ 1) :
    ‖1 + P.mu τ t*(χ:ℂ)‖ ≤ 1 - (χ/(4*N))*τ.value t^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hu := P.variance_upper hN hv t
  have hl : 1/(2*(N:ℝ)) ≤ P.variance t := by
    rw [variance,div_le_div_iff₀ (by positivity) (by have := P.pos_real t; positivity),one_mul,
      mul_comm _ (2*(N:ℝ))]
    exact hm
  have ht := τ.pos t
  have hτ := τ.small t
  have hvar := P.variance_nonneg t
  have h₁ : τ.value t ^ 2 * P.variance t * χ ≤ 1 := by
    calc
      _ ≤ τ.value t * generatorCost V h^2 * χ := by
        gcongr
        nlinarith
      _ ≤ 1 := by rwa [mul_assoc]
  have h₂ : 0 ≤ 1 - (τ.value t)^2 * P.variance t / 2 * χ := by linarith
  rw [mu,neg_mul,← sub_eq_add_neg,← Complex.ofReal_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₂]
  have hg := mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ τ.value t ^ 2 * χ/2)
  convert sub_le_sub_left hg 1 using 1
  all_goals field_simp
  ring

end Source
end Kpz.ThermalCurrent.Laurent
