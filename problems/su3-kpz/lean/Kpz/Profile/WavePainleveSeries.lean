module

public import Kpz.Profile.WavePainleveJet

/-!
# Reconstructing the polynomial pieces from integer data

Two Taylor coefficients at the midpoint generate a local approximation.
A quintic correction enforces the prescribed values and first two
derivatives at the endpoints. The proof uses only the resulting
polynomial, with all endpoint values and residuals checked independently.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

def scale : ℤ := 10^96
def unitScale : ℤ := 16*scale
def bits : ℕ := 1100
def base : ℤ := 2^bits

def Jet.scaleBy (a : Jet) (k : ℤ) : Jet := ⟨k*a.val,k*a.vel,k*a.acc⟩

instance : Sub Jet := ⟨fun a b => ⟨a.val-b.val,a.vel-b.vel,a.acc-b.acc⟩⟩

def step (v z : ℤ) := ((v + z/2) / z + base/2) % base - base/2

def expansion (c a b : ℤ) : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × List ℤ
  | 0 => (0,a,b,a+base*b,1,[b,a])
  | i+1 =>
    let (p,q,r,u,z,as) := expansion c a b i
    let m : ℤ := (i+1)*(i+2)*64*scale^2
    let cube := step (u*u*u) z
    let t := ((c*q+p)*scale^2+8*cube+m/2)/m
    (q,r,t,u+t*(z*base*base),z*base,t::as)

def expand (c a b : ℤ) (n : ℕ) : List ℤ :=
  (expansion c a b (n-1)).2.2.2.2.2.reverse

def smooth (p : List ℤ) (l r : Jet) : List ℤ :=
  let u := l - jet (-1) p
  let v := r - jet 1 p
  let b₄ := u.acc+v.acc-(v.vel-u.vel)
  let b₂ := 2*(3*(v.vel-u.vel)-u.acc-v.acc)
  let b₀ := 8*(v.val+u.val)-b₂-b₄
  let b₅ := v.acc-u.acc-3*(v.vel+u.vel-v.val+u.val)
  let b₃ := 4*(v.vel+u.vel-v.val+u.val)-2*b₅
  let b₁ := 8*(v.val-u.val)-b₃-b₅
  let p := p.map (fun x => 16*x)
  [p.getD 0 0+b₀,p.getD 1 0+b₁,p.getD 2 0+b₂,
    p.getD 3 0+b₃,p.getD 4 0+b₄,p.getD 5 0+b₅] ++ p.drop 6

structure Seed where
  degree : ℕ
  value : ℤ
  slope : ℤ
  left : Jet

def Seed.coefficients (u : Seed) (c : ℤ) (r : Jet) : List ℤ :=
  smooth (expand c u.value u.slope u.degree) u.left r

open Code in
def residual (c : ℤ) (p : List ℤ) : Code :=
  let Y := Code.series bits p
  (const 64 * second bits p - (const c + indet bits)*Y) * const (unitScale^2) -
    const 8 * Y * Y * Y

def checkEquation (c : ℤ) (u : Seed) (r : Jet) : Bool :=
  let p := u.coefficients c r
  let E := residual c p
  decide (jet (-1) p = u.left.scaleBy 16 ∧ jet 1 p = r.scaleBy 16 ∧
    (E.degree+1)*2^700*10^74 ≤ 4*unitScale^3) &&
    Code.check bits (2^700) E

end Kpz.Profile.Painleve
