import Kpz.YangianRange.FieldBalance

/-!
# Two distant probes of the ordered commutator

Suppose each probe and its commutator with the Hamiltonian stay on
one side of a cut. Moving the commutator onto the probes under the
trace eliminates the part of the Hamiltonian that crosses the cut.
The two internal ordered charges disappear by centering, leaving
products of ordinary spin traces.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {p : ℕ} {X Y F : Obs d L}

private lemma trace_pair {A B : Obs d L} (hx : Before p X) (hy : After p Y)
    (ha : Before p A) (hb : After p B) :
    ntr (X*Y*(A*B)) = ntr (X*A) * ntr (Y*B) := by
  rw [← ntr_separate (hx.mul ha) (hy.mul hb),mul_assoc X,mul_assoc X,← mul_assoc Y,
    (commute_separate ha hy).symm.eq,mul_assoc]

private lemma trace_ordered (hp : p ≤ L) (hx : Before p X) (hy : After p Y)
    (hX : ntr X = 0) (hY : ntr Y = 0) (V : Rep G (Fin d)) (q : One d) :
    ntr (X * Y * ordered V q L) = -Complex.I *
      ∑ a, ntr (X * sumSpin (adM (V.T a) q) L) * ntr (Y * sumSpin (V.T a) L) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  have hl (A : Obs d p) : ntr (Y * front p r A) = 0 := by
    rw [ntr_mul_comm,ntr_separate (prefix_before A) hy,hY,mul_zero]
  have hr (B : Obs d r) : ntr (X * back p r B) = 0 := by
    rw [ntr_separate hx (pad_after B),hX,zero_mul]
  have hfl (A : Obs d p) : ntr (X * Y * front p r A) = 0 := by
    rw [mul_assoc,(commute_separate (prefix_before A) hy).symm.eq,← mul_assoc,
      ntr_separate (hx.mul (prefix_before A)) hy,hY,mul_zero]
  have hfr (B : Obs d r) : ntr (X * Y * back p r B) = 0 := by
    rw [mul_assoc,ntr_separate hx (hy.mul (pad_after B)),hX,zero_mul]
  rw [split_ordered,Matrix.mul_add,Matrix.mul_add,ntr_add,ntr_add,hfl,hfr,zero_add,zero_add,
    mul_smul_comm,ntr_smul,Finset.mul_sum,ntr_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [split_spin, split_spin, Matrix.mul_add X,Matrix.mul_add Y,ntr_add,ntr_add,hl,hr,
    add_zero,zero_add]
  exact trace_pair hx hy (prefix_before _) (pad_after _)

theorem distant_trace (hp : p ≤ L) (hx : Before p X) (hy : After p Y)
    (hX : ntr X = 0) (hY : ntr Y = 0)
    (hf : Before p (adM F X)) (hg : After p (adM F Y))
    (V : Rep G (Fin d)) (q : One d) :
    ntr (X * Y * adM F (ordered V q L)) = -Complex.I *
      ∑ a, (ntr (X * adM F (sumSpin (adM (V.T a) q) L)) * ntr (Y * sumSpin (V.T a) L) +
        ntr (X * sumSpin (adM (V.T a) q) L) * ntr (Y * adM F (sumSpin (V.T a) L))) := by
  rw [← neg_neg (ntr _),← ntr_ad,ad_mul,Matrix.add_mul,ntr_add,
    trace_ordered hp hf hy (ad_trace ..) hY,trace_ordered hp hx hg hX (ad_trace ..)]
  simp only [ntr_ad,neg_mul,mul_neg,sum_neg_distrib,sum_add_distrib]
  ring

end Kpz.Yangian.Range
