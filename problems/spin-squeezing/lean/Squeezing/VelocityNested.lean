module

public import Squeezing.VelocitySeries
public import Squeezing.SpectrumLocal

@[expose] public section

/-!
# Locality bounds the nested commutators of a fluctuation

The parameter R is the square root of the measured volume. It may
differ from the square root of the full spin count. The first bracket
starts from the terms of the fluctuation and uses only the incidence
budget of the Hamiltonian.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward

variable {N k r : ℕ} {D H : Op N} {J K C R c : ℝ}

def many (D : Op N) : ℕ → Op N →+ Op N
  | 0 => AddMonoidHom.id _
  | n+1 => (many D n).comp (Ward.ad D)

theorem many_iter (D H : Op N) (n : ℕ) : many D n H = iter D H n := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    rw [many,AddMonoidHom.comp_apply,ih]
    clear ih
    induction n with
    | zero => rfl
    | succ n ih => rw [iter,ih,iter.eq_2 D H (n+1)]

theorem many_neg (D H : Op N) (n : ℕ) :
    many D n (Ward.ad H D) = -iter D H (n+1) := by
  have h : Ward.ad H D = -Ward.ad D H := neg_sub _ _ |>.symm
  rw [h,map_neg,←many_iter,many,AddMonoidHom.comp_apply]

theorem many_test (d : Interaction D k J) (n t : ℕ) :
    Test (many D n) (k*(t+1))
      ((2*k*J)^n * ((t+n).factorial:ℝ)/(t.factorial:ℝ)) := by
  have hj := d.positive
  induction n generalizing t with
  | zero =>
    have ht : (0:ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos _
    simp only [pow_zero,one_mul,Nat.add_zero,div_self ht.ne']
    exact id_test N _
  | succ n ih =>
    have h₁ : (0:ℝ) < (t+1).factorial := by exact_mod_cast Nat.factorial_pos _
    have h₂ : 0 ≤ ((2*(k:ℝ)*J)^n*((t+1+n).factorial:ℝ)/((t+1).factorial:ℝ)) := by positivity
    have hf := ih (t+1)
    rw [show k*(t+1+1) = k+k*(t+1) by ring] at hf
    have ht := d.step _ (k*(t+1)) h₂ hf
    rw [many,show t+(n+1) = t+1+n by omega]
    convert! ht using 1
    rw [Nat.factorial_succ t,pow_succ]
    push_cast
    have h₃ : (0:ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos _
    field_simp

/-- A convenient common constant for the first term and all ratios of
successive terms after dividing by factorials. -/
def radiusCost (k : ℕ) (C K : ℝ) := 2*k*C*(1+K)

theorem radiusCost_nonneg (k : ℕ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    0 ≤ radiusCost k C K := by unfold radiusCost; positivity

theorem nested_of_local (d : Interaction D k (C/R)) (a : Interaction H r K)
    (h : ∀ (F : Op N →+ Op N) {b : ℝ}, 0 ≤ b → Test F k b → ‖F D‖ ≤ b*(C*R))
    (hr : r ≤ k) (hR : 0 < R) (hC : 0 ≤ C) :
    Nested D H R (radiusCost k C K) := by
  have hK := a.positive
  let L := radiusCost k C K
  have hl : 0 ≤ L := radiusCost_nonneg k hC hK
  have h₁ : 2*k*C ≤ L := by
    unfold L radiusCost
    exact le_mul_of_one_le_right (by positivity) (by linarith only [hK])
  have h₂ : 2*k*C*K ≤ L := by
    unfold L radiusCost
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have ht := many_test d n 1
    rw [show k*(1+1) = k+k by ring,show 1+n=n+1 by omega,Nat.factorial_one,
      Nat.cast_one,div_one] at ht
    have hu : Test (many D n) (r+k) ((2*k*(C/R))^n*((n+1).factorial:ℝ)) :=
      fun S X hx hs => ht S X hx (hs.trans (Nat.add_le_add_right hr _))
    have ha := a.step _ k (by positivity) hu
    have hv := h _ (by positivity) ha
    rw [AddMonoidHom.comp_apply,many_neg,norm_neg] at hv
    have hl' : 2*k*(C/R) ≤ L/R := by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right h₁ hR.le
    have hi := pow_le_pow_left₀ (by positivity) hl' n
    refine hv.trans ?_
    change _ ≤ ((n+1).factorial:ℝ)*R^2*(L/R)^(n+1)
    calc
      _ = ((n+1).factorial:ℝ)*R*((2*k*(C/R))^n*(2*k*C*K)) := by ring
      _ ≤ ((n+1).factorial:ℝ)*R*((L/R)^n*L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hi h₂ (by positivity) (by positivity)) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp; rw [pow_succ]; field_simp

theorem nested (d : Fluctuation D k C R) (a : Expansion H r K (K*N))
    (hr : r ≤ k) (hR : 0 < R) :
    Nested D H R (radiusCost k C K) :=
  nested_of_local d.interaction a.interaction d.total hr hR (d.positive hR)

end Squeezing.Velocity
