module

public import Kpz.Profile.WavePainleveWitness

/-!
# Integer tests for a coupled polynomial piece

The coefficient of the linear term in the pair equations is stored
as the integer y times the common scale. All denominators are cleared
before the digit tests.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

def pointwise (b Y : ℤ) (a : List ℤ) (p : Six (List ℤ)) : Bool :=
  let S := unitScale
  let q := Code.series bits a
  let z := p.map (Code.series bits)
  let w := p.map (fun l => Code.const 4 * Code.first bits l)
  let r := Code.const S
  let y := Code.const Y
  decide ((mass p.f:ℤ) ≤ (↑(2:ℕ):ℤ)*S ∧ (mass p.t:ℤ) ≤ (↑(100:ℕ):ℤ)*S ∧
     (mass p.u:ℤ) ≤ (↑(10^20:ℕ):ℤ)*S ∧ (mass p.v:ℤ) ≤ (↑(10:ℕ):ℤ)*S) &&
  small (w.h*r + Code.const b*q*q) 533 (S^2) (10^30) &&
  small (w.f*r - z.h*z.f) 533 (S^2) (10^30) &&
  small (r*(w.t + z.f)) 533 (S^2) (10^30) &&
  small (Code.const 2*(w.u*r - q*z.v) - y*z.u) 476 (2*S^2) (10^48) &&
  small (Code.const 2*(w.v*r - q*z.u) + y*z.v) 476 (2*S^2) (10^48) &&
  small (w.j*r*r - z.t*z.u*z.v) 854 (S^3) (10^30)

noncomputable section

def sample (c : ℤ) (p : Six (List ℤ)) (s : ℝ) : Row ℝ :=
  ⟨p.map (fun a => value c a s),p.map (fun a => slope c a s)⟩

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 1000 in
lemma pointwise_valid {c b Y : ℤ} {a : List ℤ} {p : Six (List ℤ)} {s : ℝ}
    (hs : |localTime c s| ≤ 1) (hp : pointwise b Y a p = true) :
    Valid b (Y/(unitScale:ℝ)) (value c a s) (sample c p s) := by
  simp only [pointwise,Six.map,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨bf,bt,bu,bv⟩,dh⟩,df⟩,dt⟩,du⟩,dv⟩,dj⟩ := hp
  have w := Witness.val c s
  have d := Witness.diff c s
  have r := Witness.const (localTime c s) unitScale
  have y := Witness.const (localTime c s) Y
  have two := Witness.const (localTime c s) 2
  have h₂ : 0 < ((unitScale^2:ℤ):ℝ) := by rw [Int.cast_pow]; exact pow_pos pos_unit _
  have h₂' : 0 < ((2*unitScale^2:ℤ):ℝ) := by
    rw [Int.cast_mul]
    exact mul_pos (by norm_num) h₂
  have h₃ : 0 < ((unitScale^3:ℤ):ℝ) := by rw [Int.cast_pow];exact pow_pos pos_unit _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [sample,Six.map,Nat.cast_ofNat] using mass_bound hs bf
  · simpa only [sample,Six.map,Nat.cast_ofNat] using mass_bound hs bt
  · simpa only [sample,Six.map,Nat.cast_pow,Nat.cast_ofNat] using mass_bound hs bu
  · simpa only [sample,Six.map,Nat.cast_ofNat] using mass_bound hs bv
  · rw [← Nat.cast_ofNat (n:=10) (R:=ℝ),← Nat.cast_pow]
    apply (((d p.h).mul r).add (((Witness.const _ b).mul (w a)).mul (w a))).accurate hs dh h₂
      (by positivity)
    simp only [sample,Six.map,Int.cast_pow]
    ring
  · rw [← Nat.cast_ofNat (n:=10) (R:=ℝ),← Nat.cast_pow]
    apply (((d p.f).mul r).sub ((w p.h).mul (w p.f))).accurate hs df h₂ (by positivity)
    simp only [sample,Six.map,Int.cast_pow]
    ring
  · rw [← Nat.cast_ofNat (n:=10) (R:=ℝ),← Nat.cast_pow]
    apply (r.mul ((d p.t).add (w p.f))).accurate hs dt h₂ (by positivity)
    simp only [sample,Six.map,Int.cast_pow]
    ring
  · rw [← Nat.cast_ofNat (n:=10) (R:=ℝ),← Nat.cast_pow]
    apply ((two.mul (((d p.u).mul r).sub ((w a).mul (w p.v)))).sub
      (y.mul (w p.u))).accurate hs du h₂' (by positivity)
    simp only [sample,Six.map,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
    have := pos_unit
    field_simp
    ring
  · rw [← Nat.cast_ofNat (n:=10) (R:=ℝ),← Nat.cast_pow]
    apply ((two.mul (((d p.v).mul r).sub ((w a).mul (w p.u)))).add
      (y.mul (w p.v))).accurate hs dv h₂' (by positivity)
    simp only [sample,Six.map,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
    have := pos_unit
    field_simp
    ring
  · rw [← Nat.cast_ofNat (n:=10) (R:=ℝ),← Nat.cast_pow]
    apply ((((d p.j).mul r).mul r).sub (((w p.t).mul (w p.u)).mul
      (w p.v))).accurate hs dj h₃ (by positivity)
    simp only [sample,Six.map,Int.cast_pow]
    ring

end

end Kpz.Profile.Painleve
