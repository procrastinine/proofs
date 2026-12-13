module

public import Quench.Protocol.Independent

/-!
# Sampling the finite clock discrepancy

After choosing the order, labels and common time grid, two pairs
of signs at a shared quadrature give an unbiased measurement.
The cutoff tail returns zero. The same probability law works for
any finite dimension and any mesh resolution.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι κ : Type*} [Fintype κ] [Nonempty κ] {m : ℕ}
    {T : ℝ} {N M : ι → ℕ}

namespace Family

variable (A B : Family ι κ)

omit [Nonempty κ] in
theorem clock_norm (T : ℝ) (a : Fin m → κ) (u : Angles (2*m)) (i : ι) :
    ‖A.clock T a i u‖ ≤ 1 := (A.ref i).echo_le_one _

def listTrial (T : ℝ) (N : ι → ℕ) (a : Fin m → κ) : Menu ι ℝ :=
  (timeGrid (width T (2*m)) (2*m) N).bind fun u =>
    Menu.quadrature (A.clock_norm T a u) (B.clock_norm T a u)

def orderTrial (T : ℝ) (N : ι → ℕ) (m : ℕ) : Menu ι ℝ :=
  (Menu.uniform ι (Fin m → κ)).bind (A.listTrial B T N)

def clockTrial (T : ℝ) (N M : ι → ℕ) : Menu ι ℝ :=
  (Menu.orders M).bind fun
    | none => Menu.fixed 0
    | some j => A.orderTrial B T N j

theorem trial_bound (T : ℝ) (N M : ι → ℕ) : (A.clockTrial B T N M).Bounded 8 := by
  apply Menu.bind_bounded
  intro j
  cases j with
  | none => exact fun _ _ => by simp [Menu.fixed]
  | some m =>
    exact Menu.bind_bounded _ fun _ => Menu.bind_bounded _ fun _ => Menu.quadrature_bounded _ _

omit [Nonempty κ] in
theorem listTrial_mean (a : Fin m → κ) (i : ι) :
    (A.listTrial B T N a).mean i = A.discrepancy B T N a i := by
  rw [Menu.mean,listTrial,Menu.expect_bind]
  have he (u : Angles (2*m)) :
      (Menu.quadrature (A.clock_norm T a u) (B.clock_norm T a u)).expect i id =
        ‖A.clock T a i u - B.clock T a i u‖^2 :=
    Menu.quadrature_mean _ _ i
  simp only [he]
  rfl

theorem orderTrial_mean (m : ℕ) (i : ι) :
    (1/2:ℝ)^(m+1) * (A.orderTrial B T N m).mean i = A.orderError B T N i m := by
  rw [Menu.mean,orderTrial,Menu.expect_bind,Menu.expect_uniform]
  have he (a : Fin m → κ) : (A.listTrial B T N a).expect i id = A.discrepancy B T N a i :=
    A.listTrial_mean B a i
  have hp : (1:ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
  simp only [he,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,orderError,orderWeight,
    max_eq_left hp,div_eq_mul_inv,mul_assoc]

theorem trial_mean (i : ι) :
    (A.clockTrial B T N M).mean i = A.clockError B T N M i := by
  rw [Menu.mean,clockTrial,Menu.expect_bind,Menu.expect_orders]
  simp only [Menu.expect_fixed,id_eq,mul_zero,add_zero]
  exact Finset.sum_congr rfl fun j _ => A.orderTrial_mean B j i

theorem trial_error {r : ℕ} (hr : 0 < r) (i : ι) :
    ((A.clockTrial B T N M).average r).expect i (fun x => (x-A.clockError B T N M i)^2) ≤
      64 / (r:ℝ) := by
  rw [← A.trial_mean B]
  simpa only [show (8:ℝ)^2 = 64 by norm_num] using Menu.average_error (A.trial_bound B T N M) hr i

end Family

end Quench.Protocol
end
