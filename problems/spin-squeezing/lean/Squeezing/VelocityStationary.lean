module

public import Squeezing.VelocityTail
public import Squeezing.MixedStationary
public import Squeezing.GibbsSymmetry
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Time translation and repeated derivatives of thermal fluctuations

An observable at time t is defined by the same propagator as in the quench.
The bounds use locality only at time zero. Stationarity then makes them
uniform even when the common time is allowed to grow with the volume.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  Mixed NormedSpace
open scoped InnerProductSpace

variable {N k : ℕ} {H B D : Op N} {β R K C : ℝ}

def translate (H B : Op N) (t : ℝ) := star (propagator H t) * B * propagator H t

theorem stationary (h : H.toLinearMap.IsSymmetric) (B : Op N) (β t : ℝ) :
    gibbs H (translate H B t) β = gibbs H B β := by
  let W := exp ((-β:ℂ) • H)
  have hc : Commute (propagator H t) W :=
    propagator_commutes (HybridQuench.commute_scalar (Commute.refl H) (-β:ℂ)).exp_left.symm t
  have hu := (Unitary.mem_iff.mp (propagator_unitary h t)).2
  have hm : basisTrace (W*(star (propagator H t)*B*propagator H t)) = basisTrace (W*B) := by
    rw [←mul_assoc,GibbsSymmetry.cyclic,←mul_assoc (propagator H t) W,
      hc.eq,mul_assoc,←mul_assoc (propagator H t),hu,one_mul]
  change (basisTrace (W*_) / basisTrace W).re = (basisTrace (W*B) / basisTrace W).re
  rw [translate,hm]

theorem expo_translate (h : H.toLinearMap.IsSymmetric) (B : Op N) (t : ℝ) (z : ℂ) :
    expo (translate H B t) z = translate H (expo B z) t := by
  have hu := Unitary.mem_iff.mp (propagator_unitary h t)
  let u : (Op N)ˣ := ⟨star (propagator H t),propagator H t,hu.1,hu.2⟩
  let +nondep : NormedAlgebra ℚ (Op N) := .restrictScalars ℚ ℂ (Op N)
  rw [translate,expo,←GibbsSymmetry.scalar_mul,←GibbsSymmetry.mul_scalar]
  exact exp_units_conj u (z • B)

theorem mgf_translate (h : H.toLinearMap.IsSymmetric) (B : Op N) (t β x : ℝ) :
    mgf H (translate H B t) β x = mgf H B β x := by
  rw [mgf,expo_translate h,stationary h,mgf]

theorem translate_real (h : H.toLinearMap.IsSymmetric) (B : Op N) (t : ℝ) :
    translate H B t = exp (t • (Complex.I • H)) * B * exp (t • (-Complex.I • H)) := by
  have hs : star H = H := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr h
  have hp (z : ℂ) : t • (z • H) = (z*(t:ℂ)) • H := by
    rw [←smul_assoc,Complex.real_smul,mul_comm]
  rw [translate,propagator,star_exp,star_smul,hs,Complex.star_def,map_mul,
    map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal,hp,hp]

theorem derivative_at (h : H.toLinearMap.IsSymmetric) (B : Op N) (t : ℝ) :
    HasDerivAt (translate H B) (translate H (Complex.I • comm H B) t) t := by
  have hp := ((hasDerivAt_exp_smul_const (Complex.I • H) t).mul_const B).mul
    (hasDerivAt_exp_smul_const' (-Complex.I • H) t)
  rw [show translate H B = _ from funext (translate_real h B),translate_real h]
  convert! hp using 1
  change _ * (Complex.I • (H*B - B*H)) * _ = _
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,mul_apply_eq_comp,smul_apply,sub_apply,map_smul,neg_smul,
    smul_sub,map_sub,map_neg]
  rw [sub_eq_add_neg]

def derivative (H B : Op N) : ℕ → Op N
  | 0 => B
  | n+1 => Complex.I • comm H (derivative H B n)

theorem iterated (h : H.toLinearMap.IsSymmetric) (B : Op N) (n : ℕ) :
    iteratedDeriv n (translate H B) = translate H (derivative H B n) := by
  induction n with
  | zero => rw [iteratedDeriv_zero,derivative]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,derivative]
    exact funext fun t => (derivative_at h _ t).deriv

def arity (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n+1 => 2*arity k n

def budget (k : ℕ) (K C : ℝ) : ℕ → ℝ
  | 0 => C
  | n+1 => 4*arity k n*K*budget k K C n

theorem arity_le (k n : ℕ) : k ≤ arity k n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [arity]; omega

theorem derivative_hermitian (h : H.toLinearMap.IsSymmetric)
    (s : B.toLinearMap.IsSymmetric) (n : ℕ) :
    (derivative H B n).toLinearMap.IsSymmetric := by
  induction n with
  | zero => exact s
  | succ n ih => exact hermitian h ih

theorem derivative_fluctuation (a : Expansion H k K (K*N))
    (f : Fluctuation B k C R) (hr : 0 < R) (n : ℕ) :
    Fluctuation (derivative H B n) (arity k n) (budget k K C n) R := by
  induction n with
  | zero => exact f
  | succ n ih => exact ih.velocity (a.grow (arity_le _ _) le_rfl le_rfl) hr

def derivativeCost (k : ℕ) (K C β : ℝ) (n : ℕ) :=
  cost (arity k n) K (budget k K C n) β

/-- A volume-independent Gaussian bound at arbitrary times for every
positive-order derivative in the operator norm topology. -/
theorem iterated_gaussian (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Fluctuation B k C R)
    (hr : 0 < R) (hβ : 0 < β) (n : ℕ) (t x : ℝ) :
    mgf H (iteratedDeriv (n+1) (translate H B) t) β x ≤
      Real.exp (derivativeCost k K C β n*x^2) := by
  rw [iterated h,mgf_translate h,derivative]
  exact gaussian h (derivative_hermitian h s n) (a.grow (arity_le _ _) le_rfl le_rfl)
    (derivative_fluctuation a f hr n) hr hβ x

variable {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {d : ι → ℝ} {n : ℕ} {t : ℝ}

theorem iterated_tail (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Fluctuation B k C R)
    (hr : 0 < R) (hβ : 0 < β)
    (hd : ∀ i, iteratedDeriv (n+1) (translate H B) t (b i) = (d i:ℂ) • b i)
    {u : ℝ} (hu : 0 ≤ u) :
    gibbs H (tail b d u) β ≤ 2*Real.exp (-(u^2)/(4*derivativeCost k K C β n)) :=
  tail_of_gaussian h hd (iterated_gaussian h s a f hr hβ n t)
    (cost_pos _ a.positive ((derivative_fluctuation a f hr n).positive hr) hβ) hu

theorem iterated_moments (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Fluctuation B k C R)
    (hr : 0 < R) (hβ : 0 < β)
    (hd : ∀ i, iteratedDeriv (n+1) (translate H B) t (b i) = (d i:ℂ) • b i)
    (m : ℕ) :
    gibbs H (absoluteMoment b d m) β ≤
      2*(m.factorial:ℝ)*Real.exp (derivativeCost k K C β n) :=
  moment_of_gaussian h hd (iterated_gaussian h s a f hr hβ n t) m

end Squeezing.Velocity
