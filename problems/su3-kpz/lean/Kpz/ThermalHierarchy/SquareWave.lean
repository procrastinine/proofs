module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A finite substitute for the sine series of the triangular wave

Two staggered square waves of period 4N have correlation x/N on
[-N,N]. The average uses only 2N terms, since the two signs flip
simultaneously. This exact identity preserves the speed constant in
the first-moment estimate.
-/

@[expose] public section
noncomputable section

open Finset

namespace Kpz.ThermalHierarchy.SquareWave

def sign (N : ℕ) (x : ℤ) : ℝ :=
  if x % (4*N) < 2*N then 1 else -1

def triangle (N : ℕ) (x : ℤ) : ℝ :=
  (∑ y ∈ range (2*N), sign N y * sign N (y+x)) / (2*N)

variable {N : ℕ}

theorem flip (hN : 0 < N) (x : ℤ) :
    sign N (x+2*N) = - sign N x := by
  have hx := Int.emod_nonneg x (show 4*(N:ℤ) ≠ 0 by omega)
  have hy := Int.emod_lt_of_pos x (show 0 < 4*(N:ℤ) by omega)
  unfold sign
  rw [← Int.emod_add_emod x]
  split_ifs with h1 h2 h3
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h1
    omega
  · simp
  · simp
  · have h : x % (4*N) + 2*(N:ℤ) = x % (4*N) - 2*N + 4*N := by omega
    rw [h,Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)] at h1
    omega

theorem translate (hN : 0 < N) (x a : ℤ) :
    ∑ y ∈ range (2*N), sign N (y+a) * sign N (y+a+x) =
    ∑ y ∈ range (2*N), sign N y * sign N (y+x) := by
  let f (u : ℤ) := sign N u * sign N (u+x)
  let F (s : ℤ) := ∑ y ∈ range (2*N), f (y+s)
  have hs (s : ℤ) : F (s+1) = F s := by
    have hp := sum_range_sub (fun k : ℕ => f (k+s)) (2*N)
    simp only [sum_sub_distrib,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_zero,zero_add,add_right_comm (_:ℤ) 1 s,add_comm (2*(N:ℤ)) s] at hp
    have he : f (s+2*N) = f s := by
      unfold f
      rw [add_right_comm s _ x,flip hN,flip hN,neg_mul_neg]
    rw [he,sub_self] at hp
    simpa only [F,add_assoc] using sub_eq_zero.mp hp
  have hh : F a = F 0 := by
    induction a using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (hs _).trans ih
    | pred n ih => exact (by simpa using (hs (-(n:ℤ)-1)).symm : F _ = F (-(n:ℤ))).trans ih
  simpa only [F,f,add_zero] using hh

theorem average (hN : 0 < N) (a b : ℤ) :
    ∑ y ∈ range (2*N), sign N (y+a) * sign N (y+b) =
      2*N * triangle N (b-a) := by
  rw [triangle,mul_div_cancel₀ _ (show (2:ℝ)*N ≠ 0 by positivity)]
  simpa only [add_assoc,add_sub_cancel] using translate hN (b-a) a

theorem even (hN : 0 < N) (x : ℤ) : triangle N (-x) = triangle N x := by
  apply mul_left_cancel₀ (show (2:ℝ)*N ≠ 0 by positivity)
  rw [← zero_sub x,← average hN x 0,← sub_zero x,← average hN 0 x,sub_zero]
  exact sum_congr rfl fun y _ => mul_comm _ _

theorem bound (N : ℕ) (x : ℤ) : |triangle N x| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl|h
  · simp [triangle]
  rw [triangle,abs_div,abs_of_pos (show 0 < (2:ℝ)*N by positivity),div_le_one
    (show 0 < (2:ℝ)*N by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (y : ℤ) : |sign N y| = 1 := by unfold sign; split <;> simp
  simp [abs_mul,he]

theorem linear (hN : 0 < N) {x : ℤ} (hx : 0 ≤ x) (hy : x ≤ 2*(N:ℤ)) :
    triangle N x = 1 - (x:ℝ)/N := by
  let m := (2*(N:ℤ) - x).toNat
  have hm : (m:ℤ) = 2*N-x := Int.toNat_of_nonneg (by omega)
  have hr : (m:ℝ) = 2*N-x := by exact_mod_cast hm
  have hmn : m ≤ 2*N := by omega
  have he (y : ℕ) (hy' : y ∈ range (2*N)) :
      sign N y * sign N (y+x) = 2 * (if y < m then (1:ℝ) else 0) - 1 := by
    rw [mem_range] at hy'
    unfold sign
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega),
      ite_eq_left (by omega)]
    split_ifs <;> first | omega | norm_num
  have hf : {y ∈ range (2*N) | y < m} = range m := by
    ext y
    simp only [mem_filter,mem_range]
    omega
  rw [triangle,sum_congr rfl he,sum_sub_distrib,← mul_sum,sum_boole,hf,sum_const,
    nsmul_eq_mul,card_range,card_range,hr]
  push_cast
  have hn : (N:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem stagger (hN : 0 < N) {x : ℤ} (hx : |x| ≤ (N:ℤ)) :
    (N:ℝ) * triangle N (N-x) = x := by
  rw [abs_le] at hx
  rw [linear hN (by omega) (by omega)]
  push_cast
  have hn : (N:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Kpz.ThermalHierarchy.SquareWave
