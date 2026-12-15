module

public import Kpz.Profile.WavePainleveEvolutionDistribution
public import Kpz.Profile.WavePainleveEvolutionHamiltonian

/-!
# A family of logarithmic potentials

The affine factor A + B g allows both endpoints to be treated directly.
The choice (1, λ) gives the finite parameters and (0, 1) gives
the stationary primitive.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology

namespace Kpz.Profile.Painleve.Evolution

/-- Parameters for a nonzero nonnegative linear combination. -/
def Admissible (A B : ℝ) : Prop := 0 ≤ A ∧ 0 ≤ B ∧ 0 < A+B

lemma finite_parameter {b : ℝ} (hb : 0 ≤ b) : Admissible 1 b :=
  ⟨zero_le_one,hb,by positivity⟩

lemma stationary_parameter : Admissible 0 1 := by norm_num [Admissible]

def fraction (A B z : ℝ) := B / (A+B*z)

def tau (T : Tilt) (F : ℝ → ℝ) (A B t x r : ℝ) :=
  F (s t x r) * (A+B*g T t x r)

def logTau (T : Tilt) (F : ℝ → ℝ) (A B t x r : ℝ) :=
  log (tau T F A B t x r)

def phi (T : Tilt) (F : ℝ → ℝ) (A B t x r : ℝ) :=
  iteratedDeriv 2 (logTau T F A B t x) r

/-- The potential form of the Kadomtsev–Petviashvili equation. -/
def potentialKP (L : ℝ → ℝ → ℝ → ℝ) (t x r : ℝ) :=
  deriv (fun u => deriv (L u x) r) t + (iteratedDeriv 2 (L t x) r)^2/2 +
    iteratedDeriv 4 (L t x) r / 12 + iteratedDeriv 2 (fun w => L t w r) x

variable {A B t : ℝ} {f u : ℝ → ℝ} {z f' u' : ℝ}

theorem fraction_deriv (hf : HasDerivAt f f' z) (h : 0 < A+B*f z) :
    HasDerivAt (fun v => fraction A B (f v)) (-(fraction A B (f z))^2*f') z := by
  refine ((hasDerivAt_const z B).div ((hf.const_mul B).const_add A) h.ne').congr_deriv ?_
  unfold fraction
  field_simp
  ring

variable {T : Tilt} {H F : ℝ → ℝ} (hw : Weight T.q 1 H F)

include hw in
theorem log_deriv (hu : HasDerivAt u u' z) (hf : HasDerivAt f f' z) (h : 0 < A+B*f z) :
    HasDerivAt (fun v => log (F (u v) * (A+B*f v)))
      (H (u z) * u' + fraction A B (f z)*f') z := by
  have hF := weight_pos hw (u z)
  have hd := ((hw.second (u z)).comp z hu).mul ((hf.const_mul B).const_add A)
  refine (hd.log (mul_pos hF h).ne').congr_deriv ?_
  simp only [Pi.mul_apply,Function.comp_apply,fraction]
  field_simp

variable (ht : 0 < t) (x r : ℝ)
include ht

theorem Admissible.pos (h : Admissible A B) (T : Tilt) : 0 < A+B*g T t x r := by
  obtain ⟨hA,hB,ha⟩ := h
  rcases hB.eq_or_lt with hB|hB
  · subst B
    simpa using ha
  exact add_pos_of_nonneg_of_pos hA (mul_pos hB (g_pos T ht x r))

include hw

theorem tau_pos (h : Admissible A B) : 0 < tau T F A B t x r :=
  mul_pos (weight_pos hw _) (h.pos ht x r T)

theorem log_first (h : 0 < A+B*g T t x r) :
    HasDerivAt (logTau T F A B t x)
      (H (s t x r)/a t + fraction A B (g T t x r) * U T t x r) r := by
  refine (log_deriv hw (s_auxiliary x r t) (g_auxiliary T ht x r) h).congr_deriv ?_
  rw [←mul_div_assoc,mul_one]

theorem log_spatial (h : Admissible A B) :
    HasDerivAt (fun v => logTau T F A B t v r)
      (H (s t x r) * (y t x/(a t)^2) +
        fraction A B (g T t x r) * deriv (fun v => g T t v r) x) x := by
  rw [(g_position T ht x r).deriv]
  exact log_deriv hw (s_position x r ht) (g_position T ht x r) (h.pos ht x r T)

theorem log_second (h : 0 < A+B*g T t x r) :
    HasDerivAt (deriv (logTau T F A B t x))
      (-Q T t x r + fraction A B (g T t x r)*rho T t x r -
        (fraction A B (g T t x r))^2 * (U T t x r)^2) r := by
  have hH := ((hw.first (s t x r)).comp r (s_auxiliary x r t)).div_const (a t)
  have hc := fraction_deriv (g_auxiliary T ht x r) h
  refine ((hH.add (hc.mul (U_auxiliary T x r t))).congr_of_eventuallyEq ?_).congr_deriv ?_
  · have hm := ((g_auxiliary T ht x r).continuousAt.const_mul B).const_add A
    filter_upwards [hm.eventually (lt_mem_nhds h)] with z hz using (log_first hw ht x z hz).deriv
  simp only [Q]
  ring

theorem phi_value (h : 0 < A+B*g T t x r) :
    phi T F A B t x r = -Q T t x r + fraction A B (g T t x r)*rho T t x r -
      (fraction A B (g T t x r))^2 * (U T t x r)^2 := by
  rw [phi,iteratedDeriv_succ,iteratedDeriv_one,(log_second hw ht x r h).deriv]

theorem phi_zero : phi T F 1 0 t x r = -Q T t x r := by
  rw [phi_value hw ht x r (by norm_num : 0 < 1+0*g T t x r)]
  simp [fraction]

/-- The variation at zero is a two-sided derivative at every fixed point. -/
theorem phi_tangent :
    HasDerivAt (fun b => phi T F 1 b t x r) (rho T t x r) 0 := by
  have hc : HasDerivAt (fun b => fraction 1 b (g T t x r)) 1 0 := by
    refine ((hasDerivAt_id' (0:ℝ)).div (((hasDerivAt_id' (0:ℝ)).mul_const
      (g T t x r)).const_add 1) (by norm_num)).congr_deriv ?_
    norm_num
  have h := ((hc.mul_const (rho T t x r)).const_add (-Q T t x r)).sub
    ((hc.pow 2).mul_const ((U T t x r)^2))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · have hm : ContinuousAt (fun b => 1+b*g T t x r) 0 := by fun_prop
    filter_upwards [hm.eventually (lt_mem_nhds (by norm_num :
      (0:ℝ) < 1+0*g T t x r))] with b hb using phi_value hw ht x r hb
  simp [fraction]

end Kpz.Profile.Painleve.Evolution
