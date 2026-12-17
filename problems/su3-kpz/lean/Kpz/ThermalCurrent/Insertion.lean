import Kpz.ThermalCurrent.CorrelationSplit
import Kpz.ThermalState.MarkSignal

/-!
# Local insertions at a marked bond

A cut after the first site of the bond and the bond current itself
are treated together. Both give measurements on the marked interval
after the common left sweep is removed. For the two-cut pairing only
nonnegative separations are needed.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block

variable [NeZero d] [Nonempty α] {η : Bond d} {β : ℝ}
  {R : Gate α d} {Q : Matrix α α ℂ} {v : Fin N → ℝ}

variable {l m r j : ℕ}

inductive Insertion (d : ℕ) where
  | spin
  | current (X : Obs d 2)

namespace Insertion

def allows : Insertion d → ℤ → Prop
  | spin, a => 0 ≤ a
  | current _, _ => True

variable (O : Insertion d) (R Q)

/-- In the ambient interval the observed sites are l and l+1. -/
def localOp (l n : ℕ) : Joint α d n := match O with
  | spin => prefixRegister R Q n (l+1)
  | current X => siteHom α _ (padL d 0 n l 2 X)

def size (O : Insertion d) (Q : Matrix α α ℂ) := match O with
  | spin => ‖Q‖
  | current X => ‖X‖

omit [NeZero d] [Nonempty α] in
theorem size_nonneg : 0 ≤ O.size Q := by cases O <;> exact norm_nonneg _

theorem local_bound (hl : l+2 ≤ n) : ‖O.localOp R Q l n‖ ≤ O.size Q := by
  cases O with
  | spin => exact prefix_bound R Q _ _
  | current X => exact (norm_siteHom α _).trans (Kpz.Experiment.norm_padL_le hl 0 X)

theorem local_front (hl : l+2 ≤ n) :
    O.localOp R Q l (n+r) = pad (n+r) 0 (O.localOp R Q l n) := by
  cases O with
  | spin => exact prefix_pad R Q (by omega : l+1 ≤ n)
  | current X =>
    simp only [localOp, pad_site, pad_nested (by omega : 0+n ≤ n+r) hl, zero_add]

theorem local_extend (hl : l+2 ≤ m) :
    O.localOp R Q (n+l) (n+m) = extendLeft R (n+m) n (O.localOp R Q l m) := by
  cases O with
  | spin =>
    rw [localOp, localOp, extend_register R Q (by omega), Nat.add_assoc]
  | current X =>
    rw [localOp, localOp, extendLeft_site, pad_nested le_rfl hl]

def test (l : ℕ) (a : ℤ) (n : ℕ) :=
  probe (O.localOp R Q l n) (prefixRegister R Q n ((l:ℤ)+1+a).toNat)

variable (η β)

def full (m : Mark) :=
  probe (O.localOp R Q (Mark.left m) (Mark.width m))
    (registerSweep R Q (Mark.width m)) (Mark.matrix η β m)

def early (m : Mark) (a : ℤ) :=
  O.test R Q (Mark.left m) a (Mark.width m) (Mark.matrix η β m)

theorem full_bound (m : Mark) :
    ‖O.full η β R Q m‖ ≤ O.size Q * ‖Q‖ := by
  refine (probe_bound _ _ (Mark.nonnegative η β m) (Mark.normalized η β m)).trans ?_
  exact mul_le_mul (O.local_bound R Q (Mark.bounds m)) (norm_spin R Q _)
    (norm_nonneg _) (O.size_nonneg Q)

theorem early_bound (m : Mark) (a : ℤ) :
    ‖O.early η β R Q m a‖ ≤ O.size Q * ‖Q‖ := by
  refine (probe_bound _ _ (Mark.nonnegative η β m) (Mark.normalized η β m)).trans ?_
  exact mul_le_mul (O.local_bound R Q (Mark.bounds m)) (prefix_bound R Q _ _)
    (norm_nonneg _) (O.size_nonneg Q)

variable {R Q η β} {a : ℤ}

theorem before (h : Rotates R A V) (S : LaxData.Sectors A.T)
    {P : Obs d n} (hp : SpinInvariant V P) (hn : ntr P = 1) (D : Obs d m)
    (hl : l+2 ≤ m) (hq : ntr Q = 0) (ha : O.allows a) (hb : a < -(l:ℤ)) :
    O.test R Q (n+l) a (n+m) (tensor P D) = 0 := by
  cases O with
  | spin =>
    change 0 ≤ a at ha
    omega
  | current X =>
    rw [test, localOp, ← pad_nested le_rfl hl]
    exact h.before S hp hn D _ hq (by omega)

theorem erase (h : Rotates R A V) (S : LaxData.Sectors A.T)
    {P : Obs d n} (hp : SpinInvariant V P) (hn : ntr P = 1) (D : Obs d m)
    (hl : l+2 ≤ m) (ha : -(l:ℤ) ≤ a) (hb : (l:ℤ)+1+a ≤ m) :
    O.test R Q (n+l) a (n+m) (tensor P D) = O.test R Q l a m D := by
  have hj : ((l:ℤ)+1+a).toNat ≤ m := by omega
  rw [test, test, local_extend _ _ _ hl, show (((n+l:ℕ):ℤ)+1+a).toNat =
    n+((l:ℤ)+1+a).toNat by omega, ← extend_register R Q hj, h.erase _ _ S hp hn]

end Insertion

end Kpz.ThermalCurrent
