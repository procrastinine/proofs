import Kpz.ThermalTransport.Fresh

/-!
# Extending a sweep by one fresh site

Before extending the swept interval, its scalar register part already
commutes with the next gate. Only the residual can change. Consequently
a summable residual in the free interval controls extensions inside
every larger volume by telescoping one gate at a time.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState Filter
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport
namespace Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α]
    {d n m k N : ℕ} [NeZero d] (η : Bond d) (β : ℝ) (R : Gate α d)
    (A : Joint α d (m+1))

/-- Sweep k fresh sites to the left of a fixed matrix. -/
def intrinsic (k : ℕ) := extendLeft R (k+m+1) k A

/-- The same sweep in an ambient volume where N sites are available
to the left of the matrix. -/
def stage (n N k : ℕ) := pad (n+1) (N-k) (intrinsic R A k)

variable [Nonempty α]

theorem stage_full (h : N + (m+1) ≤ n+1) :
    stage R A n N N = extendLeft R (n+1) N A := by
  rw [stage,Nat.sub_self,intrinsic,extendLeft_pad (n := N+m+1) (k := N) (o := 0) (l := n+1) R A (by omega) (by omega),extendLeft_eq,zero_add]
  have e : R.Pk (r := n+1) 0 N = R.Uk N := by
    rw [← pad_full R (by omega),pad_prefix R (by omega)]
  rw [e]

theorem stage_step (h : N + (m+1) ≤ n+1) (hk : k < N) :
    stage R A n N (k+1) =
      (R.Rg (⟨N-(k+1),by omega⟩ : Fin (n+1)))ᴴ * stage R A n N k *
        R.Rg (⟨N-(k+1),by omega⟩ : Fin (n+1)) := by
  have he : N-(k+1)+(k+1+m+1) ≤ n+1 := by omega
  have hi : N-(k+1)+1 = N-k := by omega
  unfold stage intrinsic
  rw [extendLeft_step (k := k) (n := k+1+m+1) R A (by omega),pad_mul _ _ he,pad_mul _ _ he,pad_star,
    pad_gate R he _ ⟨N-(k+1),by omega⟩ (by simp),
    pad_nested_joint he (by omega),hi]
  rfl

theorem stage_change (h : N + (m+1) ≤ n+1) (hk : k < N) :
    thermal η β (stage R A n N (k+1) - stage R A n N k) ≤
      (2 * localityFactor η (β/2) + 1) * thermal η β (residual (stage R A n N k)) := by
  let i : Fin (n+1) := ⟨N-(k+1),by omega⟩
  let X := stage R A n N k
  have ha : After (N-k) (ptrA X) := by
    unfold X stage
    rw [ptrA_pad]
    exact pad_after _
  have hc := R.commute_siteHom_Rg (j := i) (Y := ptrA X)
    (fun a b => ha i (by unfold i; simp only; omega) a b)
  have he : stage R A n N (k+1) - X =
      (R.Rg i)ᴴ * residual X * R.Rg i - residual X := by
    rw [stage_step R A h hk,residual_eq,Matrix.mul_sub,Matrix.sub_mul]
    change (R.Rg i)ᴴ * X * R.Rg i - X = _
    rw [Matrix.mul_assoc _ (siteHom _ _ _),hc.1.eq,← Matrix.mul_assoc _ (R.Rg i),
      (R.Rg_unitary i).1,Matrix.one_mul,sub_sub_sub_cancel_right]
  change thermal η β (_ - X) ≤ _ * thermal η β (residual X)
  rw [he,add_mul,one_mul]
  exact (thermal_sub _ _ _ _).trans (add_le_add (gate_cost η β _ R i) le_rfl)

def raw (k : ℕ) := thermal η β (residual (intrinsic R A k))

omit [Nonempty α] in
theorem raw_nonneg (k : ℕ) : 0 ≤ raw η β R A k := thermal_nonneg _ _ _

theorem stage_residual (h : N + (m+1) ≤ n+1) (hk : k ≤ N) :
    thermal η β (residual (stage R A n N k)) ≤
      correctionBound η (β/2)^4 * raw η β R A k := by
  rw [stage,residual_pad]
  exact thermal_pad η β (by omega) _

theorem stage_increment (h : N + (m+1) ≤ n+1) (hk : k < N) :
    thermal η β (stage R A n N (k+1) - stage R A n N k) ≤
      (2 * localityFactor η (β/2) + 1) * correctionBound η (β/2)^4 * raw η β R A k := by
  have := localityFactor_pos η (β/2)
  rw [mul_assoc]
  exact (stage_change η β R A h hk).trans
    (mul_le_mul_of_nonneg_left (stage_residual η β R A h hk.le) (by positivity))

end Auxiliary

open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d m : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {R : Gate α d}

theorem Fresh.raw_summable (h : Fresh η β R) (A : Joint α d (m+1)) :
    Summable (raw η β R A) :=
  (summable_nat_add_iff 1).mp (h.summable A)

end Kpz.ThermalTransport
