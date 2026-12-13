module

public import Quench.FK.Replacement

/-!
# Monotonicity as a new imaginary-time interval grows

A measurement inside the region with stronger exchange lies between
the two homogeneous Gibbs values. It increases as either edge of that
region recedes, with total imaginary time held fixed. No translation
invariance or separation of the measurement from the interfaces is
required.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Network

open Matrix Set
variable {E J C : Type*} [Fintype E] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  (A B : Network J E)

/-- Distances u and v from the measurement to the two interfaces.
The rest of the circle has the old couplings B. -/
def inside (β u v : ℝ) (F : Matrix (J → C) (J → C) ℝ) :=
  expectation (A.heat C 0 u * B.heat C 0 (β-(u+v)) * A.heat C 0 v) F

theorem inside_zero (β : ℝ) (F : Matrix (J → C) (J → C) ℝ) :
    inside A B β 0 0 F = B.gibbs β F := by
  simp only [inside, heat_zero, zero_add, sub_zero, Matrix.one_mul, Matrix.mul_one,
    expectation, gibbs]

theorem inside_full (u v : ℝ) (F : Matrix (J → C) (J → C) ℝ) :
    inside A B (u+v) u v F = A.gibbs (u+v) F := by
  rw [inside, sub_self, heat_zero, Matrix.mul_one, ← heat_add]
  rfl

variable [Nonempty C] {A B} {β u v u' v' : ℝ} {F : Matrix (J → C) (J → C) ℝ}

theorem inside_mono (h : Oriented (B.H C - A.H C)) (hf : Oriented F)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ u') (hv' : v ≤ v') (ht : u'+v' ≤ β) :
    inside A B β u v F ≤ inside A B β u' v' F := by
  let d := u'-u
  let e := v'-v
  let m := β-(u'+v')
  have hd : 0 ≤ d := sub_nonneg.mpr hu'
  have he : 0 ≤ e := sub_nonneg.mpr hv'
  have hm : 0 ≤ m := sub_nonneg.mpr ht
  have h₁ := replace hd (Evolution.single A 0 hu)
    ((Evolution.single B 0 (add_nonneg hm he)).mul (Evolution.single A 0 hv)) h hf
  have h₂ := replace he ((Evolution.single A 0 (hu.trans hu')).mul (Evolution.single B 0 hm))
    (Evolution.single A 0 hv) h hf
  rw [Matrix.mul_assoc (A.heat C 0 u) (B.heat C 0 d), ← Matrix.mul_assoc (B.heat C 0 d),
    ← heat_add B, show d+(m+e) = β-(u+v) by unfold d e m; ring,
    ← Matrix.mul_assoc (A.heat C 0 u), ← heat_add A,
    show u+d = u' by unfold d; ring, ← Matrix.mul_assoc (A.heat C 0 u')] at h₁
  rw [Matrix.mul_assoc (A.heat C 0 u') (B.heat C 0 m), ← heat_add B,
    Matrix.mul_assoc _ (A.heat C 0 e), ← heat_add A,
    show e+v = v' by unfold e; ring] at h₂
  exact h₁.trans h₂

theorem inside_bounds (h : Oriented (B.H C - A.H C)) (hf : Oriented F)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : u+v ≤ β) :
    B.gibbs β F ≤ inside A B β u v F ∧ inside A B β u v F ≤ A.gibbs β F := by
  have h₁ := inside_mono h hf le_rfl le_rfl hu hv ht
  have hu' : u ≤ β-v := le_sub_iff_add_le.mpr ht
  have h₂ := inside_mono (β := β) h hf hu hv hu' le_rfl (sub_add_cancel β v).le
  rw [inside_zero] at h₁
  have hf' := inside_full A B (β-v) v F
  rw [sub_add_cancel] at hf'
  rw [hf'] at h₂
  exact ⟨h₁,h₂⟩

theorem symmetric_mono (h : Oriented (B.H C - A.H C)) (hf : Oriented F) (β : ℝ) :
    MonotoneOn (fun t => inside A B β t t F) (Icc 0 (β/2)) := by
  intro u hu v hv huv
  exact inside_mono h hf hu.1 hu.1 huv huv (by linarith [hv.2])

end Quench.FK.Network
