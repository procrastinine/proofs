module

public import Mbl.Heisenberg.Collar.Selection
public import Mbl.Heisenberg.Preparation.Fields
public import Mbl.Heisenberg.Locality.Hamiltonian

/-!
# Complex parameters for the rotation of an interval

The field moves along one prescribed direction. Each exchange bond has
an independent complex coefficient multiplying its physical strength.
The variables are allowed to vary on a common domain for every subinterval
of the clean cut.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

/-- A base point and direction for the fields, in units of W. -/
structure Base where
  u : ℝ
  ω : Sample
  v : Sample

/-- The field parameter and the relative strength of each exchange bond. -/
structure Point where
  z : ℂ
  bond : ℤ → ℂ

def physical (t : ℂ) : Point := ⟨t,fun _ => 1⟩

def RealPoint (x : Point) := star x.z = x.z ∧ ∀ i, star (x.bond i) = x.bond i

lemma real_physical (t : ℝ) : RealPoint (physical t) := by simp [RealPoint,physical]

structure Large (u : ℝ) : Prop where
  large : 2^20 ≤ u

/-- The extra factor eight leaves room for analytic continuation along
a complex line through the real and imaginary parts of a given point. -/
structure Allowed (u : ℝ) (x : Point) : Prop where
  field : ‖x.z‖ ≤ 8*u^(-128:ℤ)
  bonds : ∀ i, ‖x.bond i‖ ≤ 8*u^(2048:ℤ)

structure Valid (p : Base) (Λ : Finset ℤ) : Prop extends Large p.u where
  count : (2:ℝ)^Λ.card ≤ p.u
  bounded : ∀ i ∈ Λ, |p.ω i| ≤ 2
  direction : ∀ i ∈ Λ, |p.v i| ≤ 1
  clean : Clean Λ 1 (p.u^64)⁻¹ p.ω

variable {u : ℝ} {x : Point} {p : Base} {Λ Γ : Finset ℤ}

namespace Large

variable (h : Large u)
include h

lemma big : 1000000 ≤ u := le_trans (by norm_num) h.large
lemma one : 1 ≤ u := le_trans (by norm_num) h.large
lemma pos : 0 < u := zero_lt_one.trans_le h.one
lemma zp (i : ℤ) : 0 < u^i := zpow_pos h.pos _
lemma raise {i j : ℤ} (hij : i ≤ j) : u^i ≤ u^j := zpow_le_zpow_right₀ h.one hij
lemma unit {i : ℤ} (hi : i ≤ 0) : u^i ≤ 1 := (h.raise hi).trans_eq (zpow_zero _)
lemma base {i : ℤ} (hi : 1 ≤ i) : u ≤ u^i := (zpow_one _).symm.trans_le (h.raise hi)

lemma factor {a : ℝ} {i j : ℤ} (ha : a ≤ u) (hij : i < j) :
    a * u^i ≤ u^j := by
  refine (mul_le_mul_of_nonneg_right ha (h.zp i).le).trans ?_
  simpa only [zpow_add₀ h.pos.ne',zpow_one] using (h.raise (show 1+i ≤ j by omega))

lemma product {a b : ℝ} {i j k : ℤ} (hb : 0 ≤ b) (ha : a ≤ u^i) (hb' : b ≤ u^j)
    (hk : i+j ≤ k) : a*b ≤ u^k := by
  refine (mul_le_mul ha hb' hb (h.zp _).le).trans ?_
  rw [← zpow_add₀ h.pos.ne']
  exact h.raise hk

lemma plus {a b : ℝ} {i j k : ℤ} (ha : a ≤ u^i) (hb : b ≤ u^j)
    (hik : i < k) (hjk : j < k) : a+b ≤ u^k := by
  refine (add_le_add (ha.trans (h.raise (by omega : i ≤ k-1)))
    (hb.trans (h.raise (by omega : j ≤ k-1)))).trans ?_
  rw [← two_mul]
  exact h.factor (by linarith [h.big]) (by omega)

lemma physical_allowed {t : ℂ} (ht : ‖t‖ ≤ u^(-128:ℤ)) : Allowed u (physical t) := by
  refine ⟨ht.trans (le_mul_of_one_le_left (h.zp _).le (by norm_num)),fun i => ?_⟩
  simp only [physical,norm_one]
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (h.one.trans (h.base (by decide)))

end Large

namespace Valid

variable (h : Valid p Λ)
include h

lemma subset (k : Γ ⊆ Λ) : Valid p Γ :=
  ⟨h.toLarge,(pow_le_pow_right₀ (by norm_num) (card_le_card k)).trans h.count,
    fun i hi => h.bounded i (k hi),fun i hi => h.direction i (k hi),h.clean.mono k⟩

lemma dim_le : dim (Config Λ) ≤ p.u := by rw [dimension]; exact h.count

lemma card_le : (Λ.card:ℝ) ≤ p.u :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) h.count

lemma gaps : Gaps (energy Λ 1 p.ω) (p.u^64)⁻¹ := by
  intro i j hj k hk
  obtain rfl := mem_singleton.mp hj
  exact h.clean _ _ fun he => hk (mem_singleton.mpr he.symm)

lemma field_bound : ‖fieldOp Λ p.ω‖ ≤ p.u^(2:ℤ) := by
  refine (field_max Λ h.bounded).trans ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left h.card_le (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simpa only [zpow_one] using h.toLarge.factor
    (by linarith [h.toLarge.big] : 2 ≤ p.u) (by decide : (1:ℤ) < 2)

lemma direction_bound : ‖fieldOp Λ p.v‖ ≤ p.u :=
  (field_max Λ h.direction).trans (by rw [mul_one]; exact h.card_le)

end Valid

end Mbl.Heisenberg.Collar
