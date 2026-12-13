module

public import Kpz.Profile.WavePainleveTail
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Cancellation at the stationary Airy saddle

For the Airy equation the span of the four cubic monomials in
`Ai(v)` and `Ai'(v)/y` is closed under differentiation. In the scaled
variable `r = v/y²` we remove the first three orders by finding an
explicit primitive with coefficients regular on the full interval
`[0,1/2]`. The remaining cubic form has value 54 on the limiting
Airy direction at the saddle.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.Painleve

namespace Airy

@[ext] structure Form (α : Type*) where
  a : α
  b : α
  c : α
  d : α

def Form.eval (P : Form ℝ) (X Y : ℝ) :=
  P.a*X^3 + P.b*X^2*Y + P.c*X*Y^2 + P.d*Y^3

theorem Form.homogeneous (P : Form ℝ) (u X Y : ℝ) :
    P.eval (u*X) (u*Y) = u^3 * P.eval X Y := by
  unfold eval
  ring

/-- Differentiation of the exponential times the monomials. -/
def action (r : ℝ) (P : Form ℝ) : Form ℝ :=
  ⟨P.a+r*P.b, 3*P.a+P.b+2*r*P.c, 2*P.b+P.c+3*r*P.d, P.c+P.d⟩

def combine (u : ℝ) (A B C : Form ℝ) : Form ℝ :=
  ⟨A.a+u*B.a+u^2*C.a, A.b+u*B.b+u^2*C.b, A.c+u*B.c+u^2*C.c, A.d+u*B.d+u^2*C.d⟩

structure Fraction where
  k : ℕ
  p : ℝ
  q : ℝ
  s : ℝ
  t : ℝ
  v : ℝ

def Fraction.value (P : Fraction) (r : ℝ) :=
  (P.p + P.q*r + P.s*r^2 + P.t*r^3 + P.v*r^4) / (5*(r-1)^P.k)

def Fraction.slope (P : Fraction) (r : ℝ) :=
  ((P.q + 2*P.s*r + 3*P.t*r^2 + 4*P.v*r^3)*(r-1) -
    P.k * (P.p + P.q*r + P.s*r^2 + P.t*r^3 + P.v*r^4)) / (5*(r-1)^(P.k+1))

lemma Fraction.derivative (P : Fraction) {r : ℝ} (hr : r ≠ 1) :
    HasDerivAt P.value (P.slope r) r := by
  have h := hasDerivAt_id' r
  have hn := (((((h.const_mul P.q).const_add P.p).add ((h.pow 2).const_mul P.s)).add
    ((h.pow 3).const_mul P.t)).add ((h.pow 4).const_mul P.v))
  have hd := (((h.sub_const 1).pow P.k).const_mul 5)
  have he := sub_ne_zero.mpr hr
  refine (hn.div hd (show 5*(r-1)^P.k ≠ 0 by positivity)).congr_deriv ?_
  simp only [slope,Pi.pow_apply,Pi.add_apply,mul_one]
  push_cast
  rcases Nat.eq_zero_or_pos P.k with hk|hk
  · simp [hk]
    field_simp
  rw [pow_succ,show (r-1)^(P.k-1) = (r-1)^P.k/(r-1) by
    rw [eq_div_iff he,← pow_succ, Nat.sub_add_cancel hk]]
  field_simp
  ring

def sample (P : Form Fraction) (r : ℝ) : Form ℝ :=
  ⟨P.a.value r, P.b.value r, P.c.value r, P.d.value r⟩

def slopes (P : Form Fraction) (r : ℝ) : Form ℝ :=
  ⟨P.a.slope r, P.b.slope r, P.c.slope r, P.d.slope r⟩

def level0 : Form Fraction :=
  ⟨⟨1, 0, 0, 10, 6, 0⟩,
   ⟨1, 0, 0, -10, -6, 0⟩,
   ⟨1, 0, -10, -6, 0, 0⟩,
   ⟨1, 0, 10, 6, 0, 0⟩⟩

def level1 : Form Fraction :=
  ⟨⟨3, 0, -5, -45, 9, 9⟩,
   ⟨3, -5, 27, 41, -31, 0⟩,
   ⟨3, 10, 38, -10, -6, 0⟩,
   ⟨3, -20, -40, 28, 0, 0⟩⟩

def level2 : Form Fraction :=
  ⟨⟨5, -16, 164, 44, 28, -28⟩,
   ⟨5, 36, -336, 128, -32, 12⟩,
   ⟨5, -140, -36, -52, 36, 0⟩,
   ⟨5, 240, -40, 0, -8, 0⟩⟩

def primitive (δ r : ℝ) :=
  combine δ (sample level0 r) (sample level1 r) (sample level2 r)

def slopesAt (δ r : ℝ) :=
  combine δ (slopes level0 r) (slopes level1 r) (slopes level2 r)

def remainder (r : ℝ) : Form ℝ :=
  let Q := slopes level2 r
  ⟨-Q.a, -Q.b, -Q.c, -Q.d⟩

def stationary (δ r : ℝ) : Form ℝ :=
  ⟨21*δ^2/5 - r*(2*r + 6*r^2/5 + 2*δ), δ*(1 + 3*r/5), 2*r + 6*r^2/5 + 2*δ, 0⟩

theorem at_saddle (X : ℝ) : (remainder (1/9)).eval X (-(X/3)) = 54 * X^3 := by
  norm_num [remainder,Form.eval,slopes,level2,Fraction.slope]
  ring

structure FormDeriv (F : ℝ → Form ℝ) (D : Form ℝ) (x : ℝ) : Prop where
  a : HasDerivAt (fun u => (F u).a) D.a x
  b : HasDerivAt (fun u => (F u).b) D.b x
  c : HasDerivAt (fun u => (F u).c) D.c x
  d : HasDerivAt (fun u => (F u).d) D.d x

theorem sample_deriv (P : Form Fraction) {r : ℝ} (hr : r ≠ 1) :
    FormDeriv (sample P) (slopes P r) r :=
  ⟨P.a.derivative hr, P.b.derivative hr, P.c.derivative hr, P.d.derivative hr⟩

theorem primitive_deriv (δ : ℝ) {r : ℝ} (hr : r ≠ 1) :
    FormDeriv (primitive δ) (slopesAt δ r) r := by
  have h₀ := sample_deriv level0 hr
  have h₁ := sample_deriv level1 hr
  have h₂ := sample_deriv level2 hr
  exact ⟨(h₀.a.add (h₁.a.const_mul δ)).add (h₂.a.const_mul (δ^2)),
    (h₀.b.add (h₁.b.const_mul δ)).add (h₂.b.const_mul (δ^2)),
    (h₀.c.add (h₁.c.const_mul δ)).add (h₂.c.const_mul (δ^2)),
    (h₀.d.add (h₁.d.const_mul δ)).add (h₂.d.const_mul (δ^2))⟩

set_option maxHeartbeats 1400000 in
theorem cancel (δ : ℝ) {r : ℝ} (hr : r ≠ 1) (X Y : ℝ) :
    (stationary δ r).eval X Y =
      (action r (primitive δ r)).eval X Y + δ*(slopesAt δ r).eval X Y +
        δ^3*(remainder r).eval X Y := by
  have he := sub_ne_zero.mpr hr
  have h0 : action r (sample level0 r) =
      ⟨-r*(2*r+6*r^2/5),0,2*r+6*r^2/5,0⟩ := by
    ext <;> norm_num [action,level0,sample,Fraction.value] <;> field_simp <;> ring
  have h1 : action r (sample level1 r) =
      ⟨-2*r-(slopes level0 r).a,1+3*r/5-(slopes level0 r).b,
        2-(slopes level0 r).c,-(slopes level0 r).d⟩ := by
    ext <;> norm_num [action,level0,level1,sample,slopes,Fraction.value,Fraction.slope] <;>
      field_simp <;> ring
  have h2 : action r (sample level2 r) =
      ⟨21/5-(slopes level1 r).a,-(slopes level1 r).b,
        -(slopes level1 r).c,-(slopes level1 r).d⟩ := by
    ext <;> norm_num [action,level1,level2,sample,slopes,Fraction.value,Fraction.slope] <;>
      field_simp <;> ring
  have hd : action r (primitive δ r) = combine δ (action r (sample level0 r))
      (action r (sample level1 r)) (action r (sample level2 r)) := by
    ext <;> simp only [primitive,action,combine] <;> ring
  rw [hd,h0,h1,h2]
  simp only [Form.eval,stationary,remainder,combine,slopesAt]
  ring

end Airy

end Kpz.Profile.Painleve
