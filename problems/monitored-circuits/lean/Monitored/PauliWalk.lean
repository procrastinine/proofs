module

public import Monitored.PauliLaw

/-!
# A finite experiment with optional rotations

The averaging operator uses independent fair proposal signs. Expectations
of the fourth power of the squared length correspond to the third
moment of the likelihood under physical outcome sampling.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix

namespace Monitored.Pauli

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    [AddCommGroup P] (A : Frame I P)

/-- Average of a function on the two sign outcomes and the nonidentity axes. -/
def global {X : Type} (g h : P → X) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun f := axes (fun p => (f (g p) + f (h p))/2)
  map_add' f k := by
    simp only [axes, Pi.add_apply, ← add_div, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun p _ => by ring
  map_smul' c f := by
    simp only [axes, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, ← mul_div_assoc]
    congr 1
    exact sum_congr rfl fun p _ => by ring

theorem global_apply {X : Type} (g h : P → X) (f : X → ℝ) :
    global g h f = axes (fun p => (f (g p) + f (h p))/2) := rfl

def bind {X : Type} (f : (X → ℝ) →ₗ[ℝ] ℝ) (g : X → (X → ℝ) →ₗ[ℝ] ℝ) :
    (X → ℝ) →ₗ[ℝ] ℝ where
  toFun t := f fun x => g x t
  map_add' a b := by
    rw [← map_add]
    exact congrArg f (funext fun x => map_add (g x) a b)
  map_smul' c a := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg f (funext fun x => map_smul (g x) c a)

theorem bind_apply {X : Type} (f : (X → ℝ) →ₗ[ℝ] ℝ) (g : X → (X → ℝ) →ₗ[ℝ] ℝ) (t : X → ℝ) :
    bind f g t = f fun x => g x t := rfl

def Frame.readout (v : Ket I) := global (fun p => A.plus p v) (fun p => A.minus p v)

def Frame.insert (z : ℝ) (u : Angle) (v : Ket I) :=
  (1-z) • LinearMap.proj v + z • global (fun p => A.left p u v) (fun p => A.right p u v)

def Frame.round (z : ℝ) (u : Angle) (v : Ket I) := bind (A.insert z u v) A.readout

def Frame.run (z : ℝ) (u : Angle) (v : Ket I) : ℕ → (Ket I → ℝ) →ₗ[ℝ] ℝ
  | 0 => LinearMap.proj v
  | n+1 => bind (Frame.run z u v n) (A.round z u)

def Frame.cost (z : ℝ) (u : Angle) (v : Ket I) :=
  A.round z u v fun w => (weight w-weight v)^4

def power (v : Ket I) := weight v ^ 4

def normNext (d a m : ℝ) := ((d^2-1+6*(d-1)-1)*a + d*m)/(d^2-1)
def statNext (d a m : ℝ) := (4*d*a + (d^2+3*d-8)*m)/(d^2-1)
def rotate (d γ a m : ℝ) := ((d^2-1-γ*d*(d+3))*m + 4*γ*d*a)/(d^2-1)
def jump (d a m : ℝ) := (d*m-a)/(d^2-1)

theorem average_pair {X : Type} (f : (X → ℝ) →ₗ[ℝ] ℝ)
    (p q : X → ℝ) (a b c : ℝ) :
    f (fun x => (a*p x + b*q x)/c) = (a*f p + b*f q)/c := by
  have he : (fun x => (a*p x + b*q x)/c) = c⁻¹ • (a • p + b • q) := by
    ext x
    simp [div_eq_inv_mul]
  rw [he, map_smul, map_add, map_smul, map_smul]
  simp [div_eq_inv_mul]

theorem avg_power {X : Type} (f : (X → ℝ) →ₗ[ℝ] ℝ) (p q : X → ℝ) (d : ℝ) :
    f (fun x => normNext d (p x) (q x)) = normNext d (f p) (f q) :=
  average_pair _ _ _ _ _ _

theorem avg_stat {X : Type} (f : (X → ℝ) →ₗ[ℝ] ℝ) (p q : X → ℝ) (d : ℝ) :
    f (fun x => statNext d (p x) (q x)) = statNext d (f p) (f q) :=
  average_pair _ _ _ _ _ _

theorem avg_rot {X : Type} (f : (X → ℝ) →ₗ[ℝ] ℝ) (p q : X → ℝ) (d γ : ℝ) :
    f (fun x => rotate d γ (p x) (q x)) = rotate d γ (f p) (f q) :=
  average_pair _ _ _ _ _ _

theorem avg_jump {X : Type} (f : (X → ℝ) →ₗ[ℝ] ℝ) (p q : X → ℝ) (d : ℝ) :
    f (fun x => jump d (p x) (q x)) = jump d (f p) (f q) := by
  simpa only [jump, neg_one_mul, sub_eq_add_neg] using average_pair f q p d (-1) (d^2 + -1)

theorem Frame.insert_m (hd : 2 ≤ dim I) (z : ℝ) (u : Angle) (v : Ket I) :
    A.insert z u v A.stat = rotate (dim I) (z*u.mix) (power v) (A.stat v) := by
  have h : dim I ^ 2 - 1 ≠ 0 := by nlinarith
  simp only [insert, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
    global_apply, A.rotate_m, rotate, power]
  field_simp
  ring

theorem Frame.insert_a (hd : 2 ≤ dim I) (z : ℝ) (u : Angle) (v : Ket I) :
    A.insert z u v power = power v := by
  have h : dim I ^ 2 - 1 ≠ 0 := by nlinarith
  simp only [insert, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
    global_apply, power, (A.rotation_weight _ _ _).1, (A.rotation_weight _ _ _).2,
    A.axes_sum, sum_const, card_univ, nsmul_eq_mul, A.size, Nat.cast_pow]
  unfold dim at h ⊢
  field_simp
  ring

theorem Angle.mix_bound (u : Angle) : 0 ≤ u.mix ∧ u.mix ≤ 1/4 := by
  unfold mix
  constructor
  · positivity
  · nlinarith [sq_nonneg (u.c^2-u.t^2), congrArg (fun a : ℝ => a^2) u.unit']

theorem Frame.round_m (hd : 2 ≤ dim I) (z : ℝ) (u : Angle) (v : Ket I) :
    A.round z u v A.stat = statNext (dim I) (power v)
    (rotate (dim I) (z*u.mix) (power v) (A.stat v)) := by
  have he (w : Ket I) : A.readout w A.stat = statNext (dim I) (power w) (A.stat w) :=
    A.measure_m w
  simp only [round, bind_apply, he]
  rw [avg_stat, A.insert_m hd, A.insert_a hd]

variable [Nonempty I]

theorem Frame.stat_bound (v : Ket I) : 0 ≤ A.stat v ∧ A.stat v ≤ power v := by
  constructor
  · unfold stat fourth
    positivity
  have he (p : P) : A.coord v p ^ 4 ≤ weight v ^ 2 * A.coord v p ^ 2 := by
    have h₁ : 0 ≤ weight (A.plus p v) := mass_nonneg _
    have h₂ : 0 ≤ weight (A.minus p v) := mass_nonneg _
    rw [(A.sign_weight p v).1] at h₁
    rw [(A.sign_weight p v).2] at h₂
    nlinarith [mul_nonneg (mul_nonneg h₁ h₂) (sq_nonneg (A.coord v p))]
  have hsum := sum_le_sum (s := univ) (fun p _ => he p)
  have hd : 0 < dim I := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Finset.mul_sum, A.squares] at hsum
  apply le_of_mul_le_mul_left _ hd
  rw [A.scaled_stat, fourth, power, dim]
  linarith

theorem Frame.round_a (hd : 2 ≤ dim I) (z : ℝ) (u : Angle) (v : Ket I) :
    A.round z u v power = normNext (dim I) (power v)
    (rotate (dim I) (z*u.mix) (power v) (A.stat v)) := by
  have he (w : Ket I) : A.readout w power = normNext (dim I) (power w) (A.stat w) :=
    A.measure_a w
  simp only [round, bind_apply, he]
  rw [avg_power, A.insert_m hd, A.insert_a hd]

theorem Frame.cost_eq (hd : 2 ≤ dim I) (z : ℝ) (u : Angle) (v : Ket I) :
    A.cost z u v = jump (dim I) (power v)
    (rotate (dim I) (z*u.mix) (power v) (A.stat v)) := by
  have he (w : Ket I) (hw : weight w = weight v) :
      A.readout w (fun x => (weight x - weight v)^4) = jump (dim I) (power w) (A.stat w) := by
    rw [← hw]
    exact A.increment_four w
  rw [cost, round, bind_apply, ← A.insert_m hd z u v, ← A.insert_a hd z u v, ← avg_jump]
  simp only [insert, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, global_apply,
    he v rfl, he _ (A.rotation_weight _ _ _).1, he _ (A.rotation_weight _ _ _).2]

def Frame.a (z : ℝ) (u : Angle) (v : Ket I) (j : ℕ) := A.run z u v j power
def Frame.m (z : ℝ) (u : Angle) (v : Ket I) (j : ℕ) := A.run z u v j A.stat
def Frame.r (z : ℝ) (u : Angle) (v : Ket I) (j : ℕ) :=
  rotate (dim I) (z*u.mix) (A.a z u v j) (A.m z u v j)

theorem Frame.run_a (hd : 2 ≤ dim I) (z : ℝ) (u : Angle) (v : Ket I) (j : ℕ) :
    A.a z u v (j+1) = normNext (dim I) (A.a z u v j) (A.r z u v j) := by
  simp only [a, run, bind_apply, A.round_a hd]
  rw [avg_power, avg_rot]
  rfl

omit [Nonempty I] in
theorem Frame.run_m (hd : 2 ≤ dim I) (z : ℝ) (u : Angle) (v : Ket I) (j : ℕ) :
    A.m z u v (j+1) = statNext (dim I) (A.a z u v j) (A.r z u v j) := by
  simp only [m, run, bind_apply, A.round_m hd]
  rw [avg_stat, avg_rot]
  rfl

def Frame.jumps (z : ℝ) (u : Angle) (v : Ket I) (n : ℕ) :=
  ∑ j ∈ range n, A.run z u v j (A.cost z u)

theorem Frame.jumps_sum (hd : 2 ≤ dim I) (z : ℝ) (u : Angle) (v : Ket I) (n : ℕ) :
    A.jumps z u v n = ∑ j ∈ range n, jump (dim I) (A.a z u v j) (A.r z u v j) := by
  refine sum_congr rfl fun j _ => ?_
  rw [show A.cost z u = (fun w => jump (dim I) (power w)
    (rotate (dim I) (z*u.mix) (power w) (A.stat w))) from funext (A.cost_eq hd z u),
    avg_jump, avg_rot]
  rfl

end Monitored.Pauli
