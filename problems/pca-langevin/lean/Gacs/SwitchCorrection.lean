import Gacs.Passage

/-!
# A pair of approximate slow states

Around an ordered configuration add the coherence produced by each flip,
divided by the rate at which it is read. A second correction accounts for
the time the classical system takes to consume that flip. The remaining
error in the equation is quadratic in the switching rate.
-/

open Finset

noncomputable section

namespace Gacs.Readout.Model

variable {X I R : Type*} [Fintype X] [Fintype I] [Fintype R]
  [DecidableEq X] [DecidableEq I]
variable (m : Model X I R) {h r T : ℝ} {x y : X}

/-- The required properties of a classical phase and the result of one flip. -/
structure Returns (x y : X) (T : ℝ) : Prop where
  steady : ∀ j, m.write j x = x
  quiet : ∀ i, ∀ j ∈ m.keep {i}, m.write j (m.flip i x) = m.flip i x
  recovers : ∀ i, m.Passage (m.flip i x) y T

def adjust (h r : ℝ) (x : X) (i : I) (v : State X I) :=
  (h/r) • m.first i x + (2*h^2/r) • v

theorem adjust_identity (hr : m.Reads r) (hx : m.Returns x y T) (i : I)
    {v : State X I} (hv : m.ideal v = plain y - plain (m.flip i x)) :
    m.generator h (m.adjust h r x i v) + h • m.first i x -
        (2*h^2/r) • (plain y - plain x) =
      (h^2/r) • (m.field (m.first i x) -
        (2:ℝ) • (plain (m.flip i x) - plain x)) +
      (2*h^2/r) • (h • m.field v) := by
  have he : h/r * -r = -h := by have := hr.positive; field_simp
  simp only [generator, adjust, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    LinearMap.map_smul_of_tower, m.first_loss hr hx.steady i (hx.quiet i), hv]
  rw [smul_smul, he]
  module

theorem adjust_size (hh : 0 ≤ h) (hr : m.Reads r) (i : I)
    {v : State X I} (hv : Diag v) (ht : size v ≤ 2*T) (x : X) :
    massW h r (m.adjust h r x i v) ≤ (2*h^2/r) * (4+2*T) := by
  have hp := hr.positive
  have h₁ : 1 ≤ r := by
    have he := hr.many {i}
    simpa [hr.one] using he
  rw [massW, adjust]
  apply (mass_add (cost_nonneg hh hp) ..).trans
  rw [mass_smul _ _ (show 0 ≤ h/r by positivity), mass_smul _ _ (by positivity)]
  have hv' : massW h r v ≤ 2*T := (hv.mass_eq _ _).trans_le ht
  refine (add_le_add (mul_le_mul_of_nonneg_left (m.first_bound hh hp i x) (by positivity))
    (mul_le_mul_of_nonneg_left hv' (by positivity))).trans ?_
  rw [mul_add (2*h^2/r)]
  apply add_le_add_left
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg h)]

theorem adjust_error (hh : 0 ≤ h) (hr : m.Reads r)
    (hs : 16 * (Fintype.card I : ℝ) * h^2 ≤ 1)
    (hx : m.Returns x y T) (i : I) {v : State X I} (hv : Diag v)
    (ht : size v ≤ 2*T) (he : m.ideal v = plain y - plain (m.flip i x)) :
    massW h r (m.generator h (m.adjust h r x i v) + h • m.first i x -
        (2*h^2/r) • (plain y - plain x)) ≤
      (2*h^2/r) * (4 * rate (Fintype.card I) h r * (4 + 2*T)) := by
  have hp := hr.positive
  have hn := rate_pos (Fintype.card I) h hp
  rw [m.adjust_identity hr hx i he, massW]
  apply (mass_add (cost_nonneg hh hp) ..).trans
  rw [mass_smul _ _ (by positivity), mass_smul _ _ (by positivity)]
  have hf := (m.field_diag hh hr hs hv).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_left (m.second_bound hh hp i x) (by positivity))
    (mul_le_mul_of_nonneg_left hf (by positivity))).trans_eq ?_
  unfold rate
  ring

/-- The corrected vector is within `d` of the ordered point mass.
Acting on it with the microscopic generator agrees with the classical
two-state jump to within `4 λ d`. -/
structure Approx (h r d : ℝ) (x y : X) (w : State X I) : Prop where
  close : massW h r (w - plain x) ≤ d
  residual : massW h r (m.generator h w -
    rate (Fintype.card I) h r • (plain y - plain x)) ≤ 4 * rate (Fintype.card I) h r * d

theorem slow_state (hh : 0 ≤ h) (hr : m.Reads r)
    (hs : 16 * (Fintype.card I : ℝ) * h^2 ≤ 1)
    (hx : m.Returns x y T) :
    ∃ w, m.Approx h r (rate (Fintype.card I) h r * (4 + 2*T)) x y w := by
  have hp := hr.positive
  have hh' : ∀ i, ∃ v : State X I, Diag v ∧ size v ≤ 2*T ∧
      m.ideal v = plain y - plain (m.flip i x) := hx.recovers
  choose v hv using hh'
  let u := fun i => m.adjust h r x i (v i)
  refine ⟨plain x + ∑ i, u i, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    apply (mass_sum (cost_nonneg hh hp) ..).trans
    apply (sum_le_sum fun i (_ : i ∈ univ) => m.adjust_size (h := h) hh hr i
      (hv i).1 (hv i).2.1 x).trans_eq
    rw [sum_const, card_univ, nsmul_eq_mul, rate]
    ring
  · have he : m.generator h (plain x) = ∑ i, h • m.first i x := by
      rw [generator, LinearMap.add_apply, m.ideal_still hx.steady, zero_add,
        LinearMap.smul_apply, plain, field_atom, Finset.smul_sum]
      rfl
    have hrate : rate (Fintype.card I) h r • (plain y - plain x : State X I) =
        ∑ _i : I, (2*h^2/r) • (plain y - plain x : State X I) := by
      rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, rate]
      congr 1
      ring
    rw [map_add, he, add_comm, map_sum, hrate, ← sum_add_distrib, ← sum_sub_distrib]
    apply (mass_sum (cost_nonneg hh hp) ..).trans
    apply (sum_le_sum fun i (_ : i ∈ univ) => m.adjust_error hh hr hs hx i
      (hv i).1 (hv i).2.1 (hv i).2.2).trans_eq
    rw [sum_const, card_univ, nsmul_eq_mul]
    unfold rate
    ring

end Gacs.Readout.Model
