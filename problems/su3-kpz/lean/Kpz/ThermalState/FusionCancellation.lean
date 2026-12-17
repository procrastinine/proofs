import Kpz.ThermalState.FusionReverse
import Kpz.Yangian.OrderedBlock

/-!
# The intrinsic level-one operator vanishes on a rectangle

After interchanging the two triangular sums, the contribution of all
ordered pairs is a sum of single-slot actions weighted by the difference
of the suffix and prefix contents. This cancels the rapidity shifts.
-/

noncomputable section

open Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Yangian Kpz.ThermalVertex
open Kpz.Profile.Scatter Matrix Finset Equiv
open scoped Topology BigOperators Kronecker

namespace Kpz.ThermalState.Fusion

variable {n d a s b m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {p q : Fin n}

variable {N : ℕ} {G : LieAlg N}

omit [Fintype α] [DecidableEq α] in
lemma triangle_flip (f : Fin n → Fin n → Mat α) :
    ∑ p, ∑ q ∈ Ioi p, f p q = ∑ q, ∑ p ∈ Iio q, f p q := by
  have hr (i : Fin n) : Ioi i = univ.filter (i < ·) := by ext; simp
  have hl (j : Fin n) : Iio j = univ.filter (· < j) := by ext; simp
  simp only [hr,hl,Finset.sum_filter]
  exact Finset.sum_comm

def intrinsic (B : Fin (b*m) → Fin N → Mat α) (p : Fin (b*m)) (x : Fin N) :=
  (-Complex.I * (slotShift p:ℂ)) • B p x

variable {S : Perm (Fin n) →* Mat α} {B : Fin n → Fin N → Mat α}

/-- The defining representation realizes each pair by a transposition. -/
def PairAction (G : LieAlg N) (S : Perm (Fin n) →* Mat α) (B : Fin n → Fin N → Mat α) : Prop :=
  ∀ p q, p < q → ∀ x, twist G (B q) (B p) x =
    (-Complex.I / 2) • ((B p x - B q x) * S (swap p q))

theorem PairAction.incidents (h : PairAction G S B) (x : Fin N) :
    (∑ p, ∑ q ∈ Ioi p, twist G (B q) (B p) x) =
      ∑ p, (-Complex.I / 2) • (B p x * (later S p - jucys S p)) := by
  have ha (p : Fin n) :
      (∑ q ∈ Ioi p, twist G (B q) (B p) x) =
        (-Complex.I / 2) • (B p x * later S p - ∑ q ∈ Ioi p, B q x * S (swap p q)) := by
    rw [later,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.smul_sum]
    exact Finset.sum_congr rfl fun q hq => by rw [h p q (mem_Ioi.mp hq), sub_mul,swap_comm q p]
  simp_rw [ha]
  rw [← Finset.smul_sum,← Finset.smul_sum,Finset.sum_sub_distrib,
    triangle_flip (fun p q => B q x * S (swap p q))]
  simp only [jucys,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]

theorem PathSpace.cancellation {S : Perm (Fin (b*m)) →* Mat α}
    {B : Fin (b*m) → Fin N → Mat α} {v : α → ℂ}
    (hv : PathSpace S (pathContents b m) v) (hS : ∀ p q, (S (swap p q))ᴴ = S (swap p q))
    (h : PairAction G S B) (x : Fin N) :
    levelOneOn G B (intrinsic B) univ x *ᵥ v = 0 := by
  have ho (p : Fin (b*m)) : univ.filter (p < ·) = Ioi p := by ext; simp
  simp only [levelOneOn,ho]
  rw [Finset.sum_add_distrib,h.incidents,← Finset.sum_add_distrib,Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [intrinsic,add_mulVec,smul_mulVec,smul_mulVec,← mulVec_mulVec,hv.imbalance hS,
    mulVec_smul,← mul_smul,← add_smul]
  rw [show -Complex.I * (slotShift p:ℂ) + -Complex.I / 2 * (-2 * (slotShift p:ℂ)) = 0 by ring,
    zero_smul]

end Kpz.ThermalState.Fusion
