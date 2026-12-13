module

public import Squeezing.SharpPressureSelector

@[expose] public section

/-!
# Recursion for the exponential moment of a quadratic form

The diagonal costs its absolute sum. A random cut recovers every
off-diagonal entry in expectation, and conditioning turns the
remaining estimate into the same problem for the matrix 8T².
-/

noncomputable section
namespace Squeezing.SharpPressure

open GraphEnergy hiding off
open GraphEnergy.MeanField Exchange Finset ProductEnergy
open ProductEnergy.TwoPoint (off fair fair_total fair_nonneg cut_entry)

variable {N : ℕ} {p : Fin N → ℝ} {x : Fin N → Bool → ℝ} {T : Mat N} {B : ℝ}

theorem recover (T : Mat N) (v : Fin N → ℝ) :
    quad T v = (∑ i, T i i * (v i)^2) + ∑ b, fair b * across T b v v := by
  have hh : (∑ b, fair b * across T b v v) =
      ∑ i, ∑ j, off T i j * (v i*v j) := by
    unfold across
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [←cut_entry (N:=N) T i j,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [hh,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he (j : Fin N) : T i j*(v i*v j) =
      (if i=j then T i i * (v i)^2 else 0) + off T i j * (v i*v j) := by
    by_cases hij : i=j
    · subst j
      simp [off,sq]
    simp [off,hij]
  simp_rw [he]
  rw [sum_add_distrib]
  simp

namespace Coin

variable (h : Coin p x)
include h

theorem diagonal (T : Mat N) (z : Config N) :
    (∑ i, T i i * (value x z i)^2) ≤ diag T := by
  refine sum_le_sum fun i _ => ?_
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self (T i i)) (sq_nonneg _))
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [←sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (h.bound _ _)

theorem jensen (T : Mat N) (z : Config N) :
    Real.exp (quad T (value x z)) ≤ Real.exp (diag T) *
      ∑ b, fair b * Real.exp (across T b (value x z) (value x z)) := by
  rw [recover,Real.exp_add]
  refine mul_le_mul (Real.exp_le_exp.mpr (h.diagonal _ _)) ?_ (Real.exp_pos _).le
    (Real.exp_pos _).le
  exact convexOn_exp.map_sum_le (p:=fun b => across T b (value x z) (value x z))
    (fun b _ => fair_nonneg b) (fair_total N) (fun _ _ => Set.mem_univ _)

theorem recursion (hs : T.IsSymm)
    (hu : ∀ b, mgf p (mask x b) ((8:ℝ) • T^2) ≤ Real.exp B) :
    mgf p x T ≤ Real.exp (diag T + B) := by
  have hm (z : Config N) : massCoin p z * Real.exp (quad T (value x z)) ≤
      Real.exp (diag T) * ∑ b, fair b * (massCoin p z *
        Real.exp (across T b (value x z) (value x z))) := by
    refine (mul_le_mul_of_nonneg_left (h.jensen T z) (h.mass z)).trans_eq ?_
    rw [mul_left_comm (massCoin p z),Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  apply le_trans (sum_le_sum fun z _ => hm z)
  rw [←Finset.mul_sum,sum_comm,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hh := sum_le_sum (s:=univ) fun b _ => mul_le_mul_of_nonneg_left
    ((h.cut hs b).trans (hu b)) (fair_nonneg b)
  simp only [←Finset.mul_sum]
  simpa only [←Finset.sum_mul,fair_total,one_mul] using hh

theorem crude (ht : Top T B) (hb : 0 ≤ B) : mgf p x T ≤ Real.exp (N*B) := by
  have he : ∑ z, massCoin p z = 1 := coin_total p
  have hh (z : Config N) : quad T (value x z) ≤ N*B :=
    (ht _).trans ((mul_le_mul_of_nonneg_left (h.square z) hb).trans_eq (mul_comm _ _))
  refine le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (hh z)) (h.mass z)) ?_
  rw [←sum_mul,he,one_mul]

end Coin
end Squeezing.SharpPressure
