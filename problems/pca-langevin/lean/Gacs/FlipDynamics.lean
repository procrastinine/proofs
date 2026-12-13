import Gacs.FlipRates

/-!
# Dynamics of density-matrix entries for measured spins and a static sum of flips

An entry is indexed by a set `A` of flips relating its two configurations
and by the configuration `x` of its left index. A clock that can distinguish
these configurations kills this entry. Every other clock performs the
same update on the two sides. Multiplication by a flip on the left toggles
the set and flips `x`. Multiplication on the right only toggles the set.
-/

open Finset

noncomputable section

namespace Gacs.Readout

/-- `X` indexes classical configurations, `I` flip operators and `R` clocks.
The clocks that see an index difference depend only on the set of flips. -/
structure Model (X I R : Type*) [Fintype R] where
  flip : I → X → X
  undo : ∀ i, Function.Involutive (flip i)
  write : R → X → X
  keep : Finset I → Finset R
  all : keep ∅ = univ

abbrev Entry (X I : Type*) := Finset I × X

variable {X I R : Type*} [Fintype X] [Fintype I] [Fintype R]
  [DecidableEq X] [DecidableEq I]

namespace Model

variable (m : Model X I R) {h r : ℝ}

abbrev State (X I : Type*) := Vec (Entry X I)

def cost (h r : ℝ) (a : Entry X I) := weight h r a.1

omit [Fintype X] [Fintype I] [DecidableEq X] in
theorem cost_nonneg (hh : 0 ≤ h) (hr : 0 < r) (a : Entry X I) :
    0 ≤ cost h r a := weight_pos hh hr a.1

def massW (h r : ℝ) (v : State X I) := mass (cost h r) v

def plain (x : X) : State X I := atom (∅, x)

def loss (A : Finset I) : ℝ := (Fintype.card R : ℝ) - (m.keep A).card

structure Reads (r : ℝ) : Prop where
  positive : 0 < r
  many : ∀ A, (A.card:ℝ) ≤ m.loss A
  one : ∀ i, m.loss {i} = r

def jump (a : Entry X I) : State X I :=
  ∑ j ∈ m.keep a.1, atom (a.1, m.write j a.2)

def kick (i : I) (a : Entry X I) : State X I :=
  (-Complex.I) • (atom (toggle i a.1, m.flip i a.2) - atom (toggle i a.1, a.2))

def ideal : State X I →ₗ[ℂ] State X I :=
  columns m.jump - (Fintype.card R : ℝ) • LinearMap.id

def field : State X I →ₗ[ℂ] State X I :=
  columns fun a => ∑ i : I, m.kick i a

def generator (h : ℝ) : State X I →ₗ[ℂ] State X I := m.ideal + h • m.field

theorem ideal_atom (a : Entry X I) :
    m.ideal (atom a) = m.jump a - (Fintype.card R : ℝ) • atom a := by
  simp [ideal]

theorem field_atom (a : Entry X I) : m.field (atom a) = ∑ i : I, m.kick i a := by
  simp [field]

theorem evolve_atom (a : Entry X I) :
    m.generator h (atom a) + (Fintype.card R : ℝ) • atom a =
      m.jump a + h • ∑ i : I, m.kick i a := by
  rw [generator, LinearMap.add_apply, LinearMap.smul_apply, ideal_atom, field_atom]
  abel

theorem jump_bound (hh : 0 ≤ h) (hr : 0 < r) (a : Entry X I) :
    massW h r (m.jump a) ≤ (m.keep a.1).card * weight h r a.1 := by
  unfold massW jump
  apply (mass_sum (cost_nonneg hh hr) ..).trans
  simp [cost]

theorem kick_bound (hh : 0 ≤ h) (hr : 0 < r) (a : Entry X I) (i : I) :
    massW h r (m.kick i a) ≤ 2 * weight h r (toggle i a.1) := by
  rw [massW, kick, mass_scale, norm_neg, Complex.norm_I, one_mul]
  apply (mass_sub (cost_nonneg hh hr) ..).trans
  simp [cost, two_mul]

theorem collision_bound (hh : 0 ≤ h) (hr : m.Reads r)
    (hs : 16 * (Fintype.card I : ℝ) * h^2 ≤ 1) (a : Entry X I) :
    massW h r (h • m.field (atom a)) ≤
      (m.loss a.1 + 4 * rate (Fintype.card I) h r) * weight h r a.1 := by
  rw [field_atom, Finset.smul_sum]
  refine (mass_sum (cost_nonneg hh hr.positive) ..).trans ?_
  apply le_trans _ (flips_le hh hr.positive hs a.1 (hr.many _) ?_)
  · apply sum_le_sum
    intro i _
    rw [mass_smul _ _ hh]
    have hh' := mul_le_mul_of_nonneg_left (m.kick_bound hh hr.positive a i) hh
    unfold massW at hh'
    exact hh'.trans_eq (by ring)
  · intro he
    obtain ⟨i,hi⟩ := card_eq_one.mp he
    rw [hi, hr.one]

theorem column_bound (hh : 0 ≤ h) (hr : m.Reads r)
    (hs : 16 * (Fintype.card I : ℝ) * h^2 ≤ 1) (a : Entry X I) :
    massW h r (m.generator h (atom a) + (Fintype.card R : ℝ) • atom a) ≤
      ((Fintype.card R : ℝ) + 4 * rate (Fintype.card I) h r) * cost h r a := by
  rw [evolve_atom, ← field_atom]
  refine (mass_add (cost_nonneg hh hr.positive) ..).trans ?_
  refine (add_le_add (m.jump_bound hh hr.positive a) (m.collision_bound hh hr hs a)).trans_eq ?_
  unfold loss cost
  ring


theorem field_plain_bound (hh : 0 ≤ h) (hr : m.Reads r)
    (hs : 16 * (Fintype.card I : ℝ) * h^2 ≤ 1) (x : X) :
    massW h r (h • m.field (plain x)) ≤ 4 * rate (Fintype.card I) h r := by
  simpa [plain, loss, m.all] using m.collision_bound hh hr hs (∅, x)

theorem still {A : Finset I} {x : X} (hx : ∀ j ∈ m.keep A, m.write j x = x) :
    m.ideal (atom (A,x)) = -(m.loss A) • atom (A,x) := by
  have he : m.jump (A,x) = ((m.keep A).card:ℝ) • atom (A,x) := by
    unfold jump
    change (∑ j ∈ m.keep A, atom (A,m.write j x)) = _
    rw [sum_congr rfl (show ∀ j ∈ m.keep A, atom (A,m.write j x) = atom (A,x) from
      fun j h => by rw [hx j h]), sum_const, Nat.cast_smul_eq_nsmul]
  rw [ideal_atom, he, loss, neg_sub, sub_smul]

theorem ideal_still {x : X} (hx : ∀ j, m.write j x = x) :
    m.ideal (plain x) = 0 := by
  rw [plain, still _ (fun j _ => hx j)]
  simp [loss, m.all]

/-- Coherence created by one commutator on an ordered state. -/
def first (i : I) (x : X) := m.kick i (∅,x)

def pair (i j : I) (x : X) :=
  (-Complex.I) • (m.kick j ({i}, m.flip i x) - m.kick j ({i},x))

theorem first_bound (hh : 0 ≤ h) (hr : 0 < r) (i : I) (x : X) :
    massW h r (m.first i x) ≤ 2 * (4*h/r) := by
  simpa [first] using m.kick_bound hh hr (∅,x) i

omit [Fintype X] [Fintype I] in
theorem first_eq (i : I) (x : X) :
    m.first i x = (-Complex.I) • (atom ({i},m.flip i x) - atom ({i},x)) := by
  simp [first,kick]

theorem first_loss (hr : m.Reads r) {x : X} (hx : ∀ j, m.write j x = x) (i : I)
    (he : ∀ j ∈ m.keep {i}, m.write j (m.flip i x) = m.flip i x) :
    m.ideal (m.first i x) = (-r) • m.first i x := by
  rw [first_eq, map_smul, map_sub, still m he, still m (fun j _ => hx j),
    hr.one, ← smul_sub, smul_comm]

theorem first_field (i : I) (x : X) : m.field (m.first i x) = ∑ j, m.pair i j x := by
  rw [first_eq, map_smul, map_sub, field_atom, field_atom, ← sum_sub_distrib, Finset.smul_sum]
  rfl

omit [Fintype X] [Fintype I] in
theorem same_pair (i : I) (x : X) :
    m.pair i i x = (2:ℝ) • (plain (m.flip i x) - plain x) := by
  simp only [pair, kick, toggle_singleton_self, m.undo i x, plain]
  rw [← smul_sub, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_smul, one_smul]
  rw [show (2:ℝ) = 1+1 by norm_num, add_smul, one_smul]
  abel

theorem other_pair (hh : 0 ≤ h) (hr : 0 < r) {i j : I} (he : j ≠ i) (x : X) :
    massW h r (m.pair i j x) ≤ 4 * ((4*h)^2 / r) := by
  rw [massW, pair, mass_scale, norm_neg, Complex.norm_I, one_mul]
  apply (mass_sub (cost_nonneg hh hr) ..).trans
  apply (add_le_add (m.kick_bound hh hr _ _) (m.kick_bound hh hr _ _)).trans
  simp only [toggle_singleton he, weight_pair h r he]
  linarith

theorem second_bound (hh : 0 ≤ h) (hr : 0 < r) (i : I) (x : X) :
    massW h r (m.field (m.first i x) - (2:ℝ) • (plain (m.flip i x) - plain x)) ≤
      (Fintype.card I:ℝ) * (4 * ((4*h)^2 / r)) := by
  rw [first_field, ← same_pair, ← sum_erase_eq_sub (mem_univ i)]
  apply (mass_sum (cost_nonneg hh hr) ..).trans
  calc
    _ ≤ ∑ _j ∈ univ.erase i, 4 * ((4*h)^2 / r) := by
      exact sum_le_sum fun j hj => m.other_pair hh hr (mem_erase.mp hj).1 x
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) (by positivity)

end Model
end Gacs.Readout
