module

public import Kpz.Profile.WaveSchurSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Schur coordinates on the real axis

For z = −exp(t), the signs of g and j alternate with the index.
Removing those signs is equivalent to evaluating the coordinates
at exp(t). This gives a positive real recursion for the two functions
whose product is the cumulative mass.
-/

@[expose] public section

noncomputable section

open Real

namespace Kpz.Profile.Schur.Axis

def X (a : ℕ → ℝ) (L c : ℝ) (n : ℕ) (t : ℝ) := (g a L c (exp t) n).re
def V (a : ℕ → ℝ) (L c : ℝ) (n : ℕ) (t : ℝ) := (j a L c (exp t) n).re
def Y (a : ℕ → ℝ) (L c : ℝ) (n : ℕ) (t : ℝ) := exp t * V a L c n t

variable (a : ℕ → ℝ) (L c : ℝ) (t : ℝ)

lemma initial_X : X a L c 0 t =
    c * exp (-L * ((exp t)^2 + (exp t)⁻¹^2) / 2) := by
  unfold X g pair weight
  have he : Complex.exp (-(L:ℂ) * ((exp t:ℂ)^2 + (exp t:ℂ)⁻¹^2) / 2) =
      (exp (-L * ((exp t)^2 + (exp t)⁻¹^2) / 2) : ℂ) := by push_cast; rfl
  rw [he,← Complex.ofReal_mul,Complex.ofReal_re]

lemma cast_pair (n : ℕ) :
    g a L c (exp t) n = (X a L c n t:ℂ) ∧ j a L c (exp t) n = (V a L c n t:ℂ) := by
  induction n with
  | zero =>
    have he : g a L c (exp t) 0 = (X a L c 0 t:ℂ) := by
      rw [initial_X]
      simp only [g,pair,weight]
      push_cast
      rfl
    constructor
    · exact he
    change (exp t:ℂ)⁻¹*g a L c (exp t) 0 =
      (((exp t:ℂ)⁻¹*g a L c (exp t) 0).re:ℂ)
    rw [he,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re]
  | succ n ih =>
    obtain ⟨hx,hv⟩ := ih
    unfold X V g j
    unfold g at hx
    unfold j at hv
    simp only [pair,hx,hv,← Complex.ofReal_inv,← Complex.ofReal_mul,← Complex.ofReal_add,
      ← Complex.ofReal_div,Complex.ofReal_re,and_self]

lemma signs (z : ℂ) (n : ℕ) :
    g a L c (-z) n = (-1:ℂ)^n * g a L c z n ∧
      j a L c (-z) n = -((-1:ℂ)^n) * j a L c z n := by
  have he : weight L (-z) = weight L z := by simp [weight]
  unfold g j
  induction n with
  | zero => simp [pair,he]
  | succ n ih =>
    simp only [pair,ih.1,ih.2,inv_neg,pow_succ]
    constructor <;> ring

lemma initial_Y : Y a L c 0 = X a L c 0 := by
  funext l
  have hv : (exp l:ℂ) * j a L c (exp l) 0 = g a L c (exp l) 0 := by
    simp only [g,j,pair]
    rw [mul_inv_cancel_left₀ (by exact_mod_cast (exp_pos l).ne')]
  rw [(cast_pair a L c l 0).1,(cast_pair a L c l 0).2,← Complex.ofReal_mul] at hv
  exact Complex.ofReal_injective hv

lemma differentiable (n : ℕ) :
    Differentiable ℝ (X a L c n) ∧ Differentiable ℝ (V a L c n) := by
  induction n with
  | zero =>
    have hx : Differentiable ℝ (X a L c 0) := by
      have he : X a L c 0 = fun x => c * exp (-L * ((exp x)^2 + (exp x)⁻¹^2) / 2) :=
        funext (initial_X a L c)
      rw [he]
      fun_prop (disch := exact fun x => (exp_pos x).ne')
    have hv : V a L c 0 = fun x => X a L c 0 x / exp x := by
      funext x
      rw [← initial_Y,Y,mul_div_cancel_left₀ _ (exp_pos x).ne']
    exact ⟨hx,by rw [hv];fun_prop (disch := exact fun x => (exp_pos x).ne')⟩
  | succ n ih =>
    have he : ∀ x, X a L c (n+1) x =
          (exp x * X a L c n x + a (n+1)*V a L c n x) / radius a n ∧
        V a L c (n+1) x =
          (a (n+1)*X a L c n x + (exp x)⁻¹ * V a L c n x) / radius a n := by
      intro x
      have hg := cast_pair a L c x n
      unfold g j at hg
      rw [X,show V a L c (n+1) x = (j a L c (exp x) (n+1)).re from rfl,g,j]
      simp only [pair,hg.1,hg.2,← Complex.ofReal_inv,← Complex.ofReal_mul,
        ← Complex.ofReal_add,← Complex.ofReal_div,Complex.ofReal_re,and_self]
    rw [funext (fun x => (he x).1),funext (fun x => (he x).2)]
    obtain ⟨hu,hv⟩ := ih
    constructor <;> fun_prop (disch := exact fun x => (exp_pos x).ne')

end Kpz.Profile.Schur.Axis
