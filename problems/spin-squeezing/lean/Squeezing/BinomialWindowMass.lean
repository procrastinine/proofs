module

public import Squeezing.SpinBath
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# The central window of the spin charge distribution

A spin string with $k$ up spins has collective charge $k-N/2$ and
multiplicity $\binom Nk$. We bound the central multiplicity by induction,
then sum the losses from it one step at a time. Within distance
$\sqrt N/4$ of the middle the probability per allowed charge is at
least $1/(8\sqrt N)$.
-/

noncomputable section
namespace Squeezing.BinomialWindow

open Exchange SpinBath Finset

/-- Count all computational spin strings by their collective charge. -/
theorem count (N : ℕ) (r : ℝ → ℝ) :
    (∑ x : Config N, r (bathCharge x / 2)) =
      ∑ k ∈ range (N+1), (N.choose k:ℝ) * r ((k:ℝ)-(N:ℝ)/2) := by
  induction N generalizing r with
  | zero => simp [bathCharge,Config]
  | succ N ih =>
    have hs : (∑ x : Config (N+1), r (bathCharge x / 2)) =
        (∑ x : Config N, r (bathCharge x / 2 - 1/2)) +
        (∑ x : Config N, r (bathCharge x / 2 + 1/2)) := by
      let i : Fin (N+1) := 0
      have h := (Fin.insertNthEquiv (fun _ : Fin (N+1) => Bool) i).sum_comp
        (fun x => r (bathCharge x / 2))
      rw [←h,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
      congr 1
      · apply sum_congr rfl
        intro x _
        change r (bathCharge (i.insertNth (α := fun _ => Bool) false x) / 2) = _
        rw [charge_insert,ite_eq_right (by decide : ¬(false = true))]
        congr 1
        ring
      · apply sum_congr rfl
        intro x _
        change r (bathCharge (i.insertNth (α := fun _ => Bool) true x) / 2) = _
        rw [charge_insert,ite_eq_left rfl]
        congr 1
        ring
    rw [hs,ih (fun t => r (t-1/2)),ih (fun t => r (t+1/2)),
      sum_choose_succ_mul (fun k _ => r ((k:ℝ)-((N+1:ℕ):ℝ)/2)) N]
    congr 1 <;> apply sum_congr rfl <;> intro k _ <;> push_cast <;> congr 2 <;> ring

/-- The square of a central coefficient controls $16^k/(4k)$. -/
theorem central_square (k : ℕ) (hk : 1 ≤ k) :
    ((4:ℝ)^k)^2 ≤ 4*k*(k.centralBinom:ℝ)^2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.centralBinom,Nat.choose]
  | succ k _ ih =>
    have hs : ((k:ℝ)+1)*((k+1).centralBinom:ℝ) =
        2*(2*k+1)*(k.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hs' := congrArg (fun x : ℝ => x^2) hs
    rw [Nat.cast_succ,pow_succ (4:ℝ)]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (k:ℝ)+1)).mp
    linear_combination 16*((k:ℝ)+1)*ih - 4*hs' + 16*sq_nonneg (k.centralBinom:ℝ)

/-- A parity-independent lower bound on the maximal mass. -/
theorem central (N : ℕ) (hN : 2 ≤ N) :
    (2:ℝ)^N ≤ 4*Real.sqrt N*(N.choose (N/2):ℝ) := by
  let k := N/2
  have hk : 1 ≤ k := by unfold k; omega
  have hkn : 2*k ≤ N := by unfold k; omega
  have hℝ : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
  have hc : (k.centralBinom:ℝ) ≤ N.choose k := by
    apply Nat.cast_le.mpr
    simpa only [Nat.add_sub_of_le hkn,Nat.centralBinom] using Nat.choose_le_add (2*k) (N-2*k) k
  have hb : (4:ℝ)^k ≤ 2*Real.sqrt N*(k.centralBinom:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    exact (central_square k hk).trans (by
      linarith [mul_le_mul_of_nonneg_right hℝ (sq_nonneg (k.centralBinom:ℝ))])
  calc
    _ ≤ (2:ℝ)^(2*k+1) := pow_le_pow_right₀ (by norm_num) (by unfold k; omega)
    _ = (4:ℝ)^k*2 := by rw [pow_succ,pow_mul]; norm_num
    _ ≤ 4*Real.sqrt N*(N.choose k:ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg N)]

private theorem step_loss (N k : ℕ) (hk : k ≤ N) (hk' : N ≤ 2*k+1) :
    (N:ℝ) * ((N.choose k:ℝ) - N.choose (k+1)) ≤
      2*(2*(k:ℝ)+1-N)*(N.choose k:ℝ) := by
  have hr : (N.choose (k+1):ℝ) * ((k:ℝ)+1) = (N.choose k:ℝ) * ((N:ℝ)-k) := by
    rw [←Nat.cast_sub hk]
    exact_mod_cast Nat.choose_succ_right_eq N k
  have hm : (N:ℝ) ≤ 2*((k:ℝ)+1) := by
    exact_mod_cast (show N ≤ 2*(k+1) by omega)
  have hi : 0 ≤ 2*(k:ℝ)+1-N := by
    exact sub_nonneg.mpr (by exact_mod_cast hk')
  by_cases h : (N.choose (k+1):ℝ) ≤ N.choose k
  · apply (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)).trans
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N)
      (sub_nonpos.mpr (le_of_not_ge h))).trans (by positivity)

/-- Telescoping the losses gives a quadratic bound in the displacement. -/
theorem loss (N j : ℕ) (hj : N/2+j ≤ N) :
    (N:ℝ) * ((N.choose (N/2):ℝ) - N.choose (N/2+j)) ≤
      2*(j:ℝ)^2*(N.choose (N/2):ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := step_loss N (N/2+j) (by omega) (by omega)
    have hk : 2*(((N/2:ℕ):ℝ)+j)+1-N ≤ 2*(j:ℝ)+1 := by
      have hh : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
      linarith
    have hm : (N.choose (N/2+j):ℝ) ≤ N.choose (N/2) := by
      exact_mod_cast Nat.choose_le_middle (N/2+j) N
    rw [Nat.add_succ, Nat.cast_succ]
    rw [Nat.cast_add _ j] at hs
    linarith only [hs,ih (by omega),
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (N.choose (N/2+j))),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*(j:ℝ)+1 by positivity)]

/-- Every allowed charge near the middle has probability of order
$1/\sqrt N$ in the all-plus product. -/
theorem mass (N j : ℕ) (hN : 2 ≤ N) (hj : (j:ℝ) ≤ Real.sqrt N / 4) :
    (2:ℝ)^N ≤ 8*Real.sqrt N*(N.choose (N/2+j):ℝ) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hx : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨hn₀.le,by nlinarith⟩
  have hj' : 2*j ≤ N := by exact_mod_cast (show 2*(j:ℝ) ≤ N by linarith)
  have h₂ : 4*(j:ℝ)^2 ≤ N := by
    nlinarith [mul_self_le_mul_self (Nat.cast_nonneg j) hj, Real.sq_sqrt hn₀.le]
  have hc : (N.choose (N/2):ℝ) ≤ 2*(N.choose (N/2+j):ℝ) := by
    apply (mul_le_mul_iff_right₀ hn₀).mp
    linarith only [loss N j (by omega),
      mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) (N.choose (N/2)))]
  linarith only [central N hN,mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg N)]

end Squeezing.BinomialWindow
