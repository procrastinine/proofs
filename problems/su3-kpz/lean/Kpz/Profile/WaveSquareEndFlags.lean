import Kpz.Profile.WaveSquareCornerFlags
import Kpz.Profile.WaveSquareFlagLaw
import Kpz.Profile.WaveSquareThrough
import Kpz.Profile.WaveSquareFlagValidity

/-!
# The two corner laws and the transport equation for the relative loop
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Rotation Square.Disk Square.Disk.Table

variable {n : ℕ} [NeZero n] {T : Bool → ℝ}

variable {m : ℕ} {w : ℝ} {a z y : ℂ} {W : Operator n} {o : Bool}

omit [NeZero n] in
def Joins (A : Table n) (o : Bool) (z y : ℂ) (W : Operator n) : Prop :=
  W * A.read (!o) o z = A.read (!(!o)) (!o) y ∧ A.read (!o) (!o) z * W = A.read o o y

omit [NeZero n] in
lemma Joins.flip {A : Table n} (h : Joins A o z y W) (hu : W⁻¹ * W = 1) :
    Joins A (!o) y z W⁻¹ := by
  simp only [Joins,Bool.not_not] at h ⊢
  rw [← h.1,← h.2,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,
    mul_eq_one_comm.mp hu,Matrix.mul_one]
  trivial

omit [NeZero n] in
lemma loop_joins {A : Table n} (hf : A.Factorization) (ha : a ≠ 0) :
    Joins A false (far 1 a) (near 1 a) (Table.loop 1 a A) := by
  constructor
  · rw [hf.other (by norm_num) ha]
    change (_ * (A.read true false (conj (far 1 a)))ᴴ) * A.read true false (far 1 a) = _
    rw [Matrix.mul_assoc,hf.reflect,Matrix.mul_one]
    rfl
  · change A.read true true (far 1 a) *
      ((A.read true true (conj (far 1 a)))ᴴ * A.read false false (near 1 a)) = _
    rw [← Matrix.mul_assoc,mul_eq_one_comm.mp (hf.reflect true true (far 1 a)),Matrix.one_mul]

variable (P : Lattice n m w)

def intervals (P : Lattice n m w) (T : Bool → ℝ) (o : Bool) (z y : ℂ) (p : Seeded n) :=
  P.split (flags o z y p).1 (flags o z y p).2 (flags (!o) y z p).1 (flags (!o) y z p).2
    (P.arrive (T (!(!o))) y (p.1.read (!(!o)) (!o) y) p.2.1)
    (P.leave (T (!o)) z (p.1.read (!o) o z) p.2.1) (P.gain (T (!(!o))) (T (!o)) y z)

lemma valid_intervals (ht : ∀ b, 0 ≤ T b) {F : Table n → Operator n}
    (h : ∀ A, A.Factorization → Joins A o z y (F A)) :
    ∀ᵐ p ∂seeded n T, (intervals P T o z y p).Valid (F p.1) |T (!(!o))*y.im^2 - T (!o)*z.im^2| := by
  have h₁ : ∀ᵐ p ∂seeded n T, Rotation.Regular (flags o z y p).1 (flags o z y p).2 :=
    regular_ae (U := fun p => (flags o z y p).1) (V := fun p => (flags o z y p).2)
      (flags_law ht o z y)
  have h₂ : ∀ᵐ p ∂seeded n T, Rotation.Regular (flags (!o) y z p).1 (flags (!o) y z p).2 :=
    regular_ae (U := fun p => (flags (!o) y z p).1) (V := fun p => (flags (!o) y z p).2)
      (flags_law ht (!o) y z)
  have hf : ∀ᵐ p ∂seeded n T, p.1.Factorization :=
    measurePreserving_fst.quasiMeasurePreserving.ae (actual n ht).factored
  filter_upwards [h₁,h₂,hf] with p h₁ h₂ hp
  have hd (e o : Bool) (c : ℂ) : (p.1.read e o c).det ≠ 0 := by rw [hp.det]; exact one_ne_zero
  obtain ⟨ha,hb⟩ := h p.1 hp
  exact P.valid h₁ h₂ (P.carry (hd _ _ _) (hd _ _ _) (hd _ _ _) (hd _ _ _) ha hb h₁ h₂)
    (P.quotient (T (!(!o))) (T (!o)) y z (hd _ _ _) (hd _ _ _) ha h₁)
    (fun _ => P.gain_bound (T (!(!o))) (T (!o)) y z (NeZero.pos n))

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
