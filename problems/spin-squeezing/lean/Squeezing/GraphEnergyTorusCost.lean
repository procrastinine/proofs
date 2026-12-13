module

public import Squeezing.GraphEnergyTorusNorm

@[expose] public section

/-!
# Power bounds in the number of sites

For any positive exponent r with 2p ≤ d(1+r), the size of the
nonuniform part of the coupling is at most a constant times N^r.
The use of a larger exponent in the numerator lattice sum includes
the logarithmic case automatically.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

variable {N d L : ℕ} [NeZero L] {p J Jz r : ℝ}

theorem side_two {n : ℕ} (e : Fin (n+2) ≃ Point d L) : 2 ≤ L := by
  by_contra! h
  have he : L=1 := by have := NeZero.ne L; omega
  have hh := site_count e
  rw [he,one_pow] at hh
  omega

theorem strict_power (hd : 0 < d) (hr : 0 < r) : (d:ℝ) < d*(1+r) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  linarith only [mul_pos hd' hr]

theorem frob_power (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p)
    (hr : 0 < r) (h : 2*p ≤ d*(1+r)) :
    frob (profile e p) ≤ envelope d p (d*(1+r)) * (N:ℝ)^r := by
  rw [site_count_real e,←Real.rpow_natCast_mul (Nat.cast_nonneg _),
    show (d:ℝ)*r=d*(1+r)-d by ring]
  exact frob_envelope e hd hL hp (strict_power hd hr) h

def coefficient (d : ℕ) (p J r : ℝ) :=
  1+3*J^2*envelope d p (d*(1+r))+3*J

theorem coefficient_pos (hd : 0 < d) (hJ : 0 ≤ J) (hr : 0 < r) (p : ℝ) :
    0 < coefficient d p J r := by
  have he := envelope_pos hd (strict_power hd hr) p
  unfold coefficient
  positivity

theorem cost_power (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (hp' : p < d) (hz : 0 ≤ Jz) (hJ : Jz ≤ J)
    (hr : 0 < r) (h : 2*p ≤ d*(1+r)) :
    xxzCost (profile e p) J Jz ≤ coefficient d p J r * (N:ℝ)^r := by
  have hn : 0 < N := by rw [site_count e]; positivity
  have h₀ : 0 ≤ J := hz.trans hJ
  have hb : 1 ≤ (N:ℝ)^r := Real.one_le_rpow (by exact_mod_cast hn) hr.le
  refine ((regular e hd hL hp hp').cost_bound hn (gap_lt _ _).le h₀ hz hJ).trans ?_
  have he := mul_le_mul_of_nonneg_left (frob_power e hd hL hp hr h)
    (by positivity : 0 ≤ 3*J^2)
  unfold coefficient
  linarith only [he,hb,mul_le_mul_of_nonneg_left hb h₀]

theorem inner_exponent (hd : 0 < d) (hr : 0 < r) (h : 2*p < d*(1+r)) :
    ∃ w : ℝ, 0 < w ∧ w < r ∧ 2*p ≤ d*(1+w) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hh : 2*p/d-1 < r := by
    rw [sub_lt_iff_lt_add,div_lt_iff₀ hd']
    linarith only [h]
  obtain ⟨w,hw,hw'⟩ := exists_between (max_lt hr hh)
  refine ⟨w,(le_max_left _ _).trans_lt hw,hw',?_⟩
  have he := (le_max_right _ _).trans_lt hw
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hd'] at he
  linarith only [he]

end Squeezing.GraphEnergy.Torus
