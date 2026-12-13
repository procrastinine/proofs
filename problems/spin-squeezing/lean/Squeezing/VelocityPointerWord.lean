module

public import Squeezing.VelocityPointerResolvent
public import Squeezing.VelocityDirectTransfer

@[expose] public section

/-!
# Energy and charge estimates for short measurement circuits

To control the thermal derivative of a product we move each derivative
past the factors on its right. The linear term then costs only its own
thermal norm, while the pairwise errors cost operator commutators.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N : ℕ} {A B H Q : Op N} {β L D : ℝ}

theorem comm_add (T A B : Op N) : comm T (A+B) = comm T A + comm T B := by
  simp only [comm_eq,mul_add,add_mul]
  abel

theorem unit_second (ha : A ∈ unitary (Op N)) (hb : B ∈ unitary (Op N)) (T : Op N) :
    ‖comm T (comm T (A*B))‖ ≤ ‖comm T (comm T B)‖ + ‖comm T (comm T A)‖ +
      2*‖comm T A‖*‖comm T B‖ := by
  rw [leibniz,comm_add]
  have hh := (norm_add_le _ _).trans (add_le_add
    (comm_mul_norm T A (comm T B)) (comm_mul_norm T (comm T A) B))
  rw [CStarRing.norm_of_mem_unitary ha,CStarRing.norm_of_mem_unitary hb] at hh
  linarith only [hh]

theorem unit_thermal (h : H.toLinearMap.IsSymmetric)
    (ha : A ∈ unitary (Op N)) (hb : B ∈ unitary (Op N)) (β : ℝ) :
    thermal H (comm H (A*B)) β ≤ thermal H (comm H B) β + thermal H (comm H A) β +
      ‖comm B (comm H A)‖ := by
  have he : comm H (A*B) = (A*comm H B + B*comm H A)-comm B (comm H A) := by
    rw [leibniz,comm_eq B,add_sub_assoc,sub_sub_cancel]
  rw [he]
  have ht := (thermal_sub (H:=H) (β:=β) (A:=A*comm H B+B*comm H A)
    (B:=comm B (comm H A)) h).trans (add_le_add
      ((thermal_add h).trans (add_le_add (thermal_mul h) (thermal_mul h))) (thermal_le_norm h))
  rw [CStarRing.norm_of_mem_unitary ha,CStarRing.norm_of_mem_unitary hb,one_mul,one_mul] at ht
  exact ht

inductive Word (P : Op N → Prop) : ℕ → Op N → Prop where
  | empty : Word P 0 1
  | step {n : ℕ} {A B : Op N} : P A → Word P n B → Word P (n+1) (A*B)

namespace Word

variable {P : Op N → Prop} {n : ℕ}

theorem power (ha : P A) (m : ℕ) (hb : Word P n B) : Word P (n+m) (A^m*B) := by
  induction m with
  | zero => simpa only [pow_zero,one_mul,Nat.add_zero]
  | succ m ih =>
    rw [pow_succ',mul_assoc,←Nat.add_assoc]
    exact .step ha ih

theorem pair (ha : P A) (hb : P B) (i j : ℕ) : Word P (i+j) (B^j*A^i) := by
  have h : Word P i (A^i) := by
    simpa only [Nat.zero_add,mul_one] using power ha i empty
  exact power hb j h

variable (hu : ∀ U, P U → U ∈ unitary (Op N))

include hu

theorem unit (c : Word P n A) : A ∈ unitary (Op N) := by
  induction c with
  | empty => exact one_mem _
  | step h _ ih => exact mul_mem (hu _ h) ih

theorem first (c : Word P n A) (hl : ∀ U, P U → ‖comm Q U‖ ≤ L) :
    ‖comm Q A‖ ≤ n*L := by
  induction c with
  | empty => simp [commute_one]
  | step h c ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (unit_product _ _ (hu _ h) (unit hu c) Q).trans (add_le_add ih (hl _ h))

theorem second (c : Word P n A) (hl : ∀ U, P U → ‖comm Q U‖ ≤ L) (hl₀ : 0 ≤ L)
    (hd : ∀ U, P U → ‖comm Q (comm Q U)‖ ≤ D) :
    ‖comm Q (comm Q A)‖ ≤ n*D + n^2*L^2 := by
  induction c with
  | empty => simp [comm_eq]
  | @step n A B h c ih =>
    rw [Nat.cast_succ]
    refine (unit_second (hu _ h) (unit hu c) _).trans ?_
    have he := mul_le_mul (hl _ h) (first hu c hl) (norm_nonneg _) hl₀
    linarith only [he,ih,hd _ h,sq_nonneg L]

theorem energy (c : Word P n A) (h : H.toLinearMap.IsSymmetric)
    (hl : ∀ U, P U → thermal H (comm H U) β ≤ L)
    (hd : ∀ U V, P U → P V → ‖comm V (comm H U)‖ ≤ D) (hd₀ : 0 ≤ D) :
    thermal H (comm H A) β ≤ n*L + n^2*D := by
  induction c with
  | empty =>
    rw [commute_one,Nat.cast_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add]
    exact (thermal_le_norm h).trans_eq norm_zero
  | @step n A B ht c ih =>
    rw [Nat.cast_succ]
    refine (unit_thermal h (hu _ ht) (unit hu c) _).trans ?_
    have hb : ‖comm B (comm H A)‖ ≤ n * D := by
      rw [norm_flip]
      exact first hu c (fun V hv => (norm_flip _ _).trans_le (hd _ _ ht hv))
    linarith only [hb,ih,hl _ ht,hd₀,mul_nonneg (Nat.cast_nonneg n) hd₀]

end Word

def Pulse (P : Op N → Prop) (U : Op N) := ∃ B, P B ∧ ∃ p : Meter B, p.U = U

theorem pulse_unit (P : Op N → Prop) (U : Op N) (hu : Pulse P U) :
    U ∈ unitary (Op N) := by
  obtain ⟨B,_,p,rfl⟩ := hu
  exact p.unit

end Squeezing.Velocity.Pointer
