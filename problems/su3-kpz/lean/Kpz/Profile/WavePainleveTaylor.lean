module

public import Kpz.Profile.WavePainleveLocal

/-!
# Reconstructing the coupled polynomials

Each piece is specified by values at the midpoint and boundary. The
recurrence uses packed products to compute Taylor coefficients, then
a cubic matches values and derivatives at the two ends. The proof
checks the resulting polynomials independently of this recurrence.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

def Six.zip {A B C : Type} (f : A → B → C) (a : Six A) (b : Six B) : Six C :=
  ⟨f a.h b.h, f a.f b.f, f a.t b.t, f a.u b.u, f a.v b.v, f a.j b.j⟩

def fieldUnit : ℤ := 4*scale

def rounded (n d : ℤ) := (n+d/2)/d

def rhs (b Y n q2 hf f qu qv u v tuv : ℤ) : Six ℤ :=
  let D := fieldUnit
  let S := unitScale
  ⟨rounded (-b*q2*D) (4*n*S^2),rounded hf (4*n*D),rounded (-f) (4*n),
    rounded (2*qv+Y*u) (8*n*S),rounded (2*qu-Y*v) (8*n*S),rounded tuv (4*n*D^2)⟩

def tangent (b Y : ℤ) (q : Jet) (a : Six ℤ) : Row ℤ :=
  let Q := q.val*16
  let d := rhs b Y 1 (Q*Q) (a.h*a.f) a.f (Q*a.u) (Q*a.v) a.u a.v (a.t*a.u*a.v)
  ⟨a.map (4*·),d.map (4*·)⟩

def generate (b Y Q : ℤ) (a : Six ℤ) :
    ℕ → Six ℤ × Six ℤ × ℤ × Six (List ℤ)
  | 0 => (a,a,1,a.map (fun v => [v]))
  | i+1 =>
    let (w,z,r,p) := generate b Y Q a i
    let d := rhs b Y (i+1) (step (Q*Q) r) (step (z.h*z.f) r) w.f
      (step (Q*z.u) r) (step (Q*z.v) r) w.u w.v (step (z.t*z.u*z.v) r)
    let l := r*base
    (d,Six.zip (fun x y => x+l*y) z d,l,Six.zip List.cons d p)

def cubic (p : List ℤ) (l r dl dr : ℤ) : List ℤ :=
  let x := jet (-1) p
  let y := jet 1 p
  let a := l-4*x.val
  let b := r-4*y.val
  let u := dl-4*x.vel
  let v := dr-4*y.vel
  let c₀ := (2*(a+b)+u-v)/4
  let c₁ := (3*(b-a)-v-u)/4
  let c₂ := (v-u)/4
  let c₃ := (v+u-b+a)/4
  let h := p.map (4*·)
  [h.getD 0 0+c₀,h.getD 1 0+c₁,h.getD 2 0+c₂,h.getD 3 0+c₃] ++ h.drop 4

structure Entry where
  degree : ℕ
  left : Six ℤ
  mid : Six ℤ

def getLeft (last : Six ℤ) : List Entry → Six ℤ
  | [] => last
  | e::_ => e.left

def fit (b Y : ℤ) (q : List ℤ) (e : Entry) (l r : Row ℤ) : Six (List ℤ) :=
  let p := (generate b Y (jet base q).val e.mid e.degree).2.2.2.map List.reverse
  ⟨cubic p.h l.x.h r.x.h l.d.h r.d.h, cubic p.f l.x.f r.x.f l.d.f r.d.f,
    cubic p.t l.x.t r.x.t l.d.t r.d.t, cubic p.u l.x.u r.x.u l.d.u r.d.u,
    cubic p.v l.x.v r.x.v l.d.v r.d.v, cubic p.j l.x.j r.x.j l.d.j r.d.j⟩

def tip (p : Six (List ℤ)) (t : ℤ) : Row ℤ :=
  let z := p.map (jet t)
  ⟨z.map Jet.val,z.map Jet.vel⟩

def inspect (b Y : ℤ) (q : List ℤ) (e : Entry) (l r : Row ℤ) : Bool :=
  let p := fit b Y q e l r
  decide (tip p (-1) = l ∧ tip p 1 = r) && pointwise b Y q p

def here (b Y c : ℤ) (last : Six ℤ) (u : Seed) (us : List Seed) (e : Entry)
    (es : List Entry) : Bool :=
  inspect b Y (u.coefficients c (joint us)) e (tangent b Y u.left e.left)
    (tangent b Y (joint us) (getLeft last es))

def panels (b Y : ℤ) (last : Six ℤ) (c : ℤ) :
    ℕ → List Seed → List Entry → Bool
  | 0, _, _ => true
  | n+1, u::us, e::es => here b Y c last u us e es && panels b Y last (c+2) n us es
  | _+1, _, _ => false

end Kpz.Profile.Painleve
