import Kpz.YangianRange.Restriction
import Kpz.YangianRange.RationalClassification

/-!
# Exact finite-interval restrictions of the hierarchy

For a finite linear combination of charges, restrict the density
of each charge after removing scalar parts and endpoint traces.
This prescription agrees with the open translation sum in the
bulk. Among centered free restrictions, agreement in the bulk
is equivalent to equality at every interval length.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalHierarchy Periodic

variable {F : ∀ L, Obs d L} {D : ∀ n, Obs d (n+2)} {c g : Flows}

/-- The coefficients are those of the periodic boost hierarchy. -/
def freeFlow (D : ∀ n, Obs d (n+2)) (L : ℕ) : Flows →ₗ[ℝ] Obs d L :=
  Finsupp.linearCombination ℝ (fun n => restriction (D n) L)

namespace freeFlow

lemma terms (D : ∀ n, Obs d (n+2)) (L : ℕ) (c : Flows) :
    freeFlow D L c = ∑ n ∈ c.support, c n • restriction (D n) L := rfl

lemma free (D : ∀ n, Obs d (n+2)) (c : Flows) : Free (fun L => freeFlow D L c) := by
  simp only [terms,← Complex.coe_smul]
  exact Free.sum _ (fun n L => (c n:ℂ) • restriction (D n) L)
    (fun n _ => (restriction.free (D n)).smul _)

lemma trace (D : ∀ n, Obs d (n+2)) (L : ℕ) (c : Flows) :
    ntr (freeFlow D L c) = 0 := by
  simp only [terms,← Complex.coe_smul,ntr_sum,ntr_smul,restriction.trace,mul_zero,sum_const_zero]

lemma herm (hd : ∀ n, (D n)ᴴ = D n) (L : ℕ) (c : Flows) :
    (freeFlow D L c)ᴴ = freeFlow D L c := by
  rw [terms,conjTranspose_sum]
  exact sum_congr rfl fun _ _ => by rw [conjTranspose_smul,star_trivial,restriction.herm (hd _)]

lemma invariant (hi : ∀ n, SpinInvariant V (D n)) (L : ℕ) (c : Flows) :
    SpinInvariant V (freeFlow D L c) := by
  intro a
  rw [terms]
  exact Commute.sum_left _ _ _ fun n _ => (restriction.invariant (hi n) L a).smul_left _

lemma agrees (D : ∀ n, Obs d (n+2)) (c : Flows) :
    Ends (fun L => freeFlow D L c - combination D L c) := by
  let f (n L : ℕ) := (c n:ℂ) • (restriction (D n) L - interval (traceFree (D n)) L)
  apply (Ends.sum c.support f (fun n _ => (restriction.agrees (D n)).smul _)).congr
  exact Eventually.of_forall fun L => by
    simp only [f,smul_sub,sum_sub_distrib,terms,combination_sum,Complex.coe_smul]

theorem exact_iff (hf : Free F) (hz : ntr (F 1) = 0) :
    Ends (fun L => F L - combination D L c) ↔ ∀ L, F L = freeFlow D L c := by
  constructor
  · intro he
    have eq : F = (fun L => freeFlow D L c) := hf.equal (free D c) (hz.trans (trace D 1 c).symm)
      ((he.sub (agrees D c)).congr (Eventually.of_forall fun _ => by abel))
    exact congrFun eq
  intro h
  exact (agrees D c).congr (Eventually.of_forall fun L => by rw [h L])

theorem unique (hn : ∀ n, topPart (D n) ≠ 0)
    (h : ∀ L, freeFlow D L c = freeFlow D L g) : c = g := by
  apply combination_unique hn (agrees D c)
  exact (agrees D g).congr (Eventually.of_forall fun L => by rw [h L])

theorem pair (Q : RationalSquare V) (c : Flows) (v : Fin N → ℝ) :
    PairTest V (fun L => freeFlow (Density Q) L c) v :=
  (agrees (Density Q) c).combination_test
    (Eventually.of_forall (fun L => invariant (Density.invariant Q) L c)) v

end freeFlow
end Kpz.Yangian.Range
