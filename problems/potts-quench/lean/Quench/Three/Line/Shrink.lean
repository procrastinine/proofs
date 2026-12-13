module

public import Quench.Three.Line.Exterior

/-!
# Comparing a two-mark spectral sum to one shorter period
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus RowSpectrum Real Spectral
open scoped Classical

variable {M m l : ℕ} {f : Colour → ℝ}
local notation "Ω₀" => (ringVacuum Colour M)
local notation "X" => (Fin M → Colour)

namespace Period

variable [NeZero M] {S : RowSpectrum Colour M} {L b d : ℕ}

def factor (M L j : ℕ) :=
  exp (1/4-(L:ℝ)/(16*M)-(j:ℝ)/(8*M))

theorem factor_pos (M L j : ℕ) : 0 < factor M L j := exp_pos _

theorem outgoing_anti (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ)
    (i : X) (hj : d ≤ j) : outgoing S f k j i ≤ outgoing S f k d i := by
  refine sum_le_sum fun a _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ((S.line a).square_nonneg _ _)
      ((S.line a).square_le_one _ ell_pos.le ell_upper) hj) (sq_nonneg _)
  exact le_rfl

theorem vacuum_anti (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ)
    (hj : d ≤ j) : vacuumMode S f k j ≤ vacuumMode S f k d :=
  sum_le_sum fun i _ => outgoing_anti S f k i hj

theorem vacuum_le_square (h : IsolatedVacuum S) (f : Colour → ℝ) (k : ℤ) (d l : ℕ) :
    vacuumMode S f k d ≤ S.squareMode ell f k d l := by
  rw [mode_outgoing]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (Modular.window S origin))
    fun i _ _ => mul_nonneg (pow_nonneg ((S.line i).square_nonneg _ _) _)
      (outgoing_nonneg _ _ _ _ _))
  refine (sum_congr rfl fun i hi => ?_).le
  rw [h.equal _ hi,one_pow,one_mul]
  rfl

theorem shorten_exp (hd : d ≤ M) (hb : M ≤ b) (hj : L+2*j ≤ 4*b) :
    exp (-(1/4)*((b-d:ℕ):ℝ)/M) ≤ factor M L j := by
  have hm := NeZero.pos M
  have hh : (d:ℝ) ≤ M := by exact_mod_cast hd
  have ht : (L:ℝ)+2*j ≤ 4*b := by exact_mod_cast hj
  rw [factor,exp_le_exp,Nat.cast_sub (hd.trans hb)]
  field_simp
  linarith

theorem shorten (h : IsolatedVacuum S) (i : X) (hi : i ∉ Modular.window S origin)
    (hd : d ≤ M) (hb : M ≤ b) (hj : L+2*j ≤ 4*b) :
    (S.line i).square Ω₀ ell ^ b ≤ factor M L j * (S.line i).square Ω₀ ell ^ d := by
  have hx := (S.line i).square_nonneg Ω₀ ell
  have hs := (TraceBound.power_upper hx (h.drop i hi) (b-d)).trans (shorten_exp hd hb hj)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (pow_nonneg hx d))
  rw [← pow_add,Nat.sub_add_cancel (hd.trans hb)]

theorem subtract (h : IsolatedVacuum S) (f : Colour → ℝ) (k : ℤ)
    (hj : 2*j ≤ L) (hl : 2*M ≤ L) (hd : d ≤ M) (hd' : d ≤ j) (i : X) :
    |(S.line i).square Ω₀ ell ^ (L-j) * outgoing S f k j i -
      (S.line i).square Ω₀ ell ^ L * vacuumMode S f k j| ≤
      factor M L j * ((S.line i).square Ω₀ ell ^ (M-d) * outgoing S f k d i +
        (S.line i).square Ω₀ ell ^ M * vacuumMode S f k d) := by
  have hx := (S.line i).square_nonneg Ω₀ ell
  have hp := factor_pos M L j
  have hv := vacuumMode_nonneg S f k d
  have hu := outgoing_nonneg S f k d i
  by_cases hi : i ∈ Modular.window S origin
  · have he : vacuumMode S f k j = outgoing S f k j i := by
      obtain ⟨a,ha⟩ := card_eq_one.mp h.single
      rw [ha,mem_singleton] at hi
      subst i
      change (∑ i ∈ Modular.window S origin, outgoing S f k j i) = _
      rw [ha,sum_singleton]
    rw [he,h.equal i hi,one_pow,one_pow,sub_self,abs_zero]
    positivity
  rw [mul_add,← mul_assoc,← mul_assoc]
  have hu' := outgoing_nonneg S f k j i
  have hv' := vacuumMode_nonneg S f k j
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (shorten h i hi (by omega) (by omega) (by omega)) (outgoing_anti S f k i hd')
      hu' (by positivity)
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul (shorten h i hi le_rfl (by omega) (by omega)) (vacuum_anti S f k hd')
    hv' (by positivity)

end Period

end Quench.Potts.Three.Magnetic
end
