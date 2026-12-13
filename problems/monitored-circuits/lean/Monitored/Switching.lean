module

public import Monitored.Filling

/-!
# Winding phase cancellation by switching independent fillings

The observable includes the mass of the individual configuration.
The switch need not preserve the arm event on its complement.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Winding

variable {Ω ι : Type*} [Fintype Ω]

/-- The primitive cube roots give a factor of exactly one half. -/
lemma turn (z : ℂ) (hz : z^2 + z + 1 = 0) : ‖(1+z)/2‖ = (1 : ℝ)/2 := by
  have hc : z^3 = 1 := by
    calc
      z^3 = 1 + (z^2 + z + 1) * (z - 1) := by ring
      _ = 1 := by rw [hz]; ring
  have hp : ‖z‖^3 = 1 := by rw [← norm_pow,hc,norm_one]
  have hm : ‖z‖ = 1 := by
    have ht : 0 < ‖z‖^2 + ‖z‖ + 1 := by positivity
    have ht' : (‖z‖ - 1) * (‖z‖^2 + ‖z‖ + 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_right ht.ne')
  have hh : 1 + z = -z^2 := by
    calc
      _ = z^2 + z + 1 - z^2 := by ring
      _ = _ := by rw [hz]; ring
  rw [norm_div,hh,norm_neg,norm_pow,hm]
  norm_num

/-- At a successful block the local ratio satisfies the cyclotomic
equation, in either orientation. Other switches preserve that ratio. -/
structure Switches (X : Ω → ℂ) (s : ι → Ω → ℝ) where
  flip : ι → Equiv.Perm Ω
  z : ι → Ω → ℂ
  local_rule (i x) : X (flip i x) = z i x * X x
  fixed (i j x) : i ≠ j → z j (flip i x) = z j x
  angle (i x) : (s i x = 0 ∧ z i x = 1) ∨
    (s i x = 1 ∧ z i x ^ 2 + z i x + 1 = 0)

namespace Switches

variable {X : Ω → ℂ} {s : ι → Ω → ℝ} (T : Switches X s)
def factor (T : Switches X s) (i : ι) (x : Ω) := (1 + T.z i x) / 2

omit [Fintype Ω] in
lemma norm_factor (i : ι) (x : Ω) : ‖T.factor i x‖ = 1 - s i x / 2 := by
  unfold factor
  rcases T.angle i x with ⟨hs,hz⟩ | ⟨hs,hz⟩
  · rw [hz,hs]
    norm_num
  · rw [turn _ hz,hs]
    norm_num

lemma average (I : Finset ι) :
    ∑ x, X x = ∑ x, (∏ i ∈ I, T.factor i x) * X x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let Y (x : Ω) := (∏ j ∈ I, T.factor j x) * X x
    have he : ∑ x, Y (T.flip i x) = ∑ x, Y x := Equiv.sum_comp (T.flip i) Y
    rw [ih]
    change ∑ x, Y x = _
    calc
      _ = (∑ x, Y x) + (∑ x, (Y (T.flip i x) - Y x)) / 2 := by
        rw [sum_sub_distrib,he]; ring
      _ = _ := by
        rw [div_eq_mul_inv,sum_mul,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        have hp : ∏ j ∈ I, T.factor j (T.flip i x) = ∏ j ∈ I, T.factor j x := by
          apply prod_congr rfl
          intro j hj
          simp [factor,T.fixed i j x (ne_of_mem_of_not_mem hj hi).symm]
        unfold Y
        rw [prod_insert hi,hp,T.local_rule]
        unfold factor
        ring

include T

theorem cancellation {w : Ω → ℝ} {d : ι → Ω → ℝ} {b ε : ℝ}
    (h : Estimates w s d b ε) (he : ε ≤ 1/8) (hx : ∀ x, ‖X x‖ ≤ w x)
    (I : Finset ι) :
    ‖∑ x, X x‖ ≤ (1 - b/16)^I.card * ∑ x, w x := by
  rw [T.average I]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h.frequency I he))
  apply sum_le_sum
  intro x _
  rw [norm_mul,norm_prod,mul_comm]
  simp_rw [T.norm_factor]
  exact mul_le_mul_of_nonneg_right (hx x) (prod_nonneg fun i _ => h.multiplier_nn i x)

end Switches

end Monitored.Winding
