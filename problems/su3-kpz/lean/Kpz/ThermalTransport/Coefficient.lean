import Kpz.ThermalTransport.Static

/-!
# A geometric bound for the local commutator series

On a support of radius $r$ the tracial norm estimate has a binomial
factor. The elementary bound by the sum of the row in Pascal's triangle
separates the support and the order of differentiation.
-/

noncomputable section

open Kpz.Setting

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d}

theorem Supported.coefficient {v : Loc d} {r : ℕ} (hv : Supported v r)
    (η : Bond d) (t : ℝ) (n : ℕ) :
    ‖ec t n‖ * ‖(η.Kloc^n) v‖ ≤ 2 * 4^r * (4*η.M*|t|)^n * ‖v‖ := by
  have hM := η.M_pos
  let s := 2*r+1
  have h : ((s+n).choose s : ℝ) = (s+n).factorial / (s.factorial * n.factorial : ℝ) :=
    Nat.cast_add_choose ℝ
  have hc : ((s+n).choose s : ℝ) ≤ 2^(s+n) := by exact_mod_cast Nat.choose_le_two_pow (s+n) s
  have h1 : (s.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have h2 : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [norm_ec]
  calc
    _ ≤ |t|^n / (n.factorial:ℝ) *
        ((2*η.M)^n * ((s+n).factorial / s.factorial : ℝ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left (η.norm_Kloc_pow_le v hv n) (by positivity)
    _ = ((s+n).choose s : ℝ) * (2*η.M*|t|)^n * ‖v‖ := by
      rw [h,mul_pow (2*η.M)]; field_simp
    _ ≤ 2^(s+n) * (2*η.M*|t|)^n * ‖v‖ := by gcongr
    _ = _ := by
      have he : (2:ℝ)^(s+n) = 2 * 4^r * 2^n := by
        unfold s
        rw [pow_add,pow_add,pow_mul]; norm_num; ring
      rw [he,show 4*η.M*|t| = 2*(2*η.M*|t|) by ring,mul_pow (2:ℝ)]
      ring

end Kpz.ThermalTransport
