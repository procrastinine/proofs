import Kpz.ModeExclusion.SpinMoment

/-!
# Moments needed for the cubic correction to an interval spin

At unit susceptibility the fourth and sixth moments have leading
terms 3 n² and 15 n³. No symmetry under reversal of the chosen spin
is needed. In particular its third moment is allowed to be nonzero.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.ThermalState
variable {n k : ℕ}

namespace Interval

omit [NeZero d] in
lemma empty_moment (q : Matrix (Fin d) (Fin d) ℂ) {k : ℕ} (hk : k ≠ 0) :
    moment q 0 k = 0 := by
  simp [moment,charge,hk,ntr_zero]

lemma degree_zero (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : moment q n 0 = 1 := by
  rw [moment,pow_zero,ntr_one]

lemma degree_one (ht : trace q = 0) (n : ℕ) : moment q n 1 = 0 := by
  rw [moment,pow_one,ntr,charge_trace (show ntr q = 0 by simp [ntr,ht]),mul_zero]

omit [NeZero d] in
lemma star_charge (hh : qᴴ = q) (n : ℕ) : (charge (L := n) q)ᴴ = charge q := by
  simp only [charge,conjTranspose_sum,conjTranspose_loc,hh]

lemma site_square (hh : qᴴ = q) (hn : chi q = 1) : ntr (q^2) = 1 := by
  rw [sq,site_chi hh 0,hn,Complex.ofReal_one]

lemma degree_two (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (n : ℕ) :
    moment q n 2 = n := by
  have he := charge_square (L:=n) (show ntr q = 0 by simp [ntr,ht])
  rw [star_charge hh,hh,site_chi hh 0,hn,Complex.ofReal_one,mul_one] at he
  rw [moment,sq,he]

lemma degree_three (ht : trace q = 0) (n : ℕ) :
    moment q n 3 = (n:ℂ)*ntr (q^3) := by
  have ht' : ntr q = 0 := by simp [ntr,ht]
  induction n with
  | zero => simp [empty_moment _ (by decide : 3 ≠ 0)]
  | succ n ih =>
    rw [step]
    norm_num [sum_range_succ,Nat.choose,degree_zero,degree_one ht,ih,ht',ntr_one]
    ring

lemma degree_four_general (hh : qᴴ = q) (ht : ntr q = 0) (n : ℕ) :
    moment q n 4 = (n:ℂ)*ntr (q^4) + 3*n*(n-1)*(ntr (q^2))^2 := by
  have h₁ (j : ℕ) : moment q j 1 = 0 := by
    rw [moment,pow_one,ntr,charge_trace ht,mul_zero]
  have h₂ (j : ℕ) : moment q j 2 = (j:ℂ)*ntr (q^2) := by
    have he := charge_square (L:=j) ht
    rw [star_charge hh,hh] at he
    rw [moment,sq,sq,he]
  induction n with
  | zero => simp [empty_moment _ (by decide : 4 ≠ 0)]
  | succ n ih =>
    rw [step]
    norm_num [sum_range_succ,Nat.choose,degree_zero,h₁,h₂,ih,ht,ntr_one]
    ring

lemma degree_four (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (n : ℕ) :
    moment q n 4 = (n:ℂ)*ntr (q^4) + 3*n*(n-1) := by
  rw [degree_four_general hh (ntr_eq_zero_of_trace _ ht),site_square hh hn,one_pow,mul_one]

set_option maxHeartbeats 850000 in
lemma degree_six (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (n : ℕ) :
    moment q n 6 = (n:ℂ)*ntr (q^6) + n*(n-1)*(15*ntr (q^4)+10*ntr (q^3)^2) +
      15*n*(n-1)*(n-2) := by
  have ht' : ntr q = 0 := by simp [ntr,ht]
  induction n with
  | zero => simp [empty_moment _ (by decide : 6 ≠ 0)]
  | succ n ih =>
    rw [step]
    norm_num [sum_range_succ,Nat.choose,degree_zero,degree_one ht,degree_two hh ht hn,
      degree_three ht,degree_four hh ht hn,site_square hh hn,ih,ht',ntr_one]
    ring

end Interval
end Kpz.ModeExclusion.Microscopic
