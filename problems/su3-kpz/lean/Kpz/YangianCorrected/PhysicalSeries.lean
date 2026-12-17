import Kpz.YangianCorrected.SpinTest
import Kpz.YangianCorrected.FundamentalUnitary
import Kpz.YangianCorrected.CoefficientRTT
import Kpz.YangianCorrected.InitialCoefficients

/-!
# The corrected charge and the physical order of a sweep

The coproduct for the physical spin is ordered from left to right.
For the scattering series we change the sign of the second generator.
This reverses the order of multiplication and puts the right interval
on the left of the product.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
open Axis Finset Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι A : Type*} [Ring A]
namespace Fundamental
variable {q j p l : Triple A}

theorem residual_neg (q j : Triple A) : residual q (-j) = -residual q j := by
  simp only [residual,Pi.neg_apply,neg_lie,lie_neg,neg_neg]
  noncomm_ring

theorem covariant_neg (h : Covariant q j) : Covariant q (-j) := by
  constructor <;> simp only [Pi.neg_apply,lie_neg,h.ee,h.ef,h.eh,h.fe,h.ff,h.fh,h.he,h.hf,h.hh,
    neg_zero,mul_neg]

theorem apart_neg (h : Apart q j) : Apart q (-j) := by
  intro i k
  rw [Pi.neg_apply,lie_neg,h i k,neg_zero]

variable [StarRing A]

def SpinStar (q : Triple A) := ∀ i, star (q i) = q (opp i)
def LevelStar (q : Triple A) := ∀ i, star (q i) = -q (opp i)

theorem spinStar_sum {s : Finset ι} {F : ι → Triple A}
    (h : ∀ i ∈ s, SpinStar (F i)) : SpinStar (∑ i ∈ s, F i) := by
  intro a
  rw [Finset.sum_apply,Finset.sum_apply,star_sum]
  exact sum_congr rfl fun i hi => h i hi a

theorem levelStar_sum {s : Finset ι} {F : ι → Triple A}
    (h : ∀ i ∈ s, LevelStar (F i)) : LevelStar (∑ i ∈ s, F i) := by
  intro a
  rw [Finset.sum_apply,Finset.sum_apply,star_sum,← sum_neg_distrib]
  exact sum_congr rfl fun i hi => h i hi a

theorem SpinStar.twist (x : SpinStar q) (y : SpinStar p) (h : Apart q p) :
    LevelStar (Corrected.twist q p) := by
  intro a
  cases a <;> simp only [Corrected.twist,two_mul,opp,star_add,star_sub,star_mul,
    x _,y _,h.symm.mul] <;> abel

theorem LevelStar.neg (x : LevelStar j) : LevelStar (-j) := by
  intro i
  rw [Pi.neg_apply,star_neg,x i,Pi.neg_apply]

theorem LevelStar.add (x : LevelStar j) (y : LevelStar l) : LevelStar (j+l) := by
  intro i
  rw [Pi.add_apply,Pi.add_apply,star_add,x i,y i]
  abel

section Matrices
variable {α : Type*} [Fintype α] [DecidableEq α] {q j : Triple (Matrix α α ℂ)}

theorem Compact.closed (hc : Compact q j) : Closed q j :=
  closed_of_adjoint (hc.zero e) (hc.zero h) (hc.one e) (hc.one h)

end Matrices
end Fundamental

namespace Chain

variable {C : Chain ι A} {m k n : ℕ} {s t : Finset ι}

/-- The physical site spins are Hermitian and the correction vectors
are skew-Hermitian in the Cartesian basis. -/
structure Compact [StarRing A] (C : Chain ι A) : Prop where
  site : ∀ x, Fundamental.SpinStar (C.site x)
  term : ∀ i, Fundamental.LevelStar (C.term i)

theorem Compact.ordered [StarRing A] (hc : C.Compact) (m n : ℕ) :
    Fundamental.LevelStar (Corrected.ordered C.site m n) := by
  apply Fundamental.levelStar_sum
  intro y _
  apply Fundamental.SpinStar.twist (Fundamental.spinStar_sum fun x _ => hc.site x) (hc.site y)
  exact (apart_total fun x _ hx => (C.separate x y hx).symm).symm

theorem Compact.charge [StarRing A] (hc : C.Compact) (m n : ℕ) (s : Finset ι) :
    Fundamental.Compact (total C.site m n) (-C.charge m n s) :=
  ⟨Fundamental.spinStar_sum (fun x _ => hc.site x),
    ((hc.ordered m n).add (Fundamental.levelStar_sum fun i _ => hc.term i)).neg⟩

variable [Algebra ℂ A]

def row (C : Chain ι A) (m n : ℕ) (s : Finset ι) :=
  Fundamental.series (total C.site m n) (-C.charge m n s)

def Solves (C : Chain ι A) (m n : ℕ) (s : Finset ι) :=
  Fundamental.Solution (total C.site m n) (-C.charge m n s) (C.row m n s)

theorem Solves.cut [DecidableEq ι] (hm : m ≤ k) (hn : k ≤ n) (hs : C.Inside m k s)
    (ht : C.Inside k n t) (hx : C.Solves m n (s ∪ t)) (hl : C.Solves m k s)
    (hr : C.Solves k n t) :
    C.row m n (s ∪ t) = Fundamental.convolution (C.row k n t) (C.row m k s) := by
  have ha : Apart (total C.site m k) (total C.site k n) :=
    apart_total fun y hy _ => (apart_total fun x _ hx =>
      (C.separate x y (hx.trans_le hy)).symm).symm
  have hb : Apart (total C.site k n) (-C.charge m k s) := Fundamental.apart_neg (apart_total fun _ hy _ => C.apart_right hs hy).symm
  have he : Apart (total C.site m k) (-C.charge k n t) := Fundamental.apart_neg (apart_total fun _ _ hx => (C.apart_left ht hx).symm).symm
  have hf := Fundamental.apart_neg (Fundamental.apart_neg (C.apart_charge hs ht)).symm
  have hd : Disjoint s t := disjoint_left.mpr fun i hi hj =>
    not_le.mpr (C.support i) ((hs i hi).2.trans (ht i hj).1)
  have hg : -C.charge m n (s ∪ t) =
      Fundamental.joint (total C.site k n) (-C.charge k n t)
        (total C.site m k) (-C.charge m k s) := by
    unfold charge Fundamental.joint
    rw [ordered_join C.site hm hn,sum_union hd,Fundamental.flip_twist ha.symm]
    abel
  unfold Solves at *
  rw [total_join C.site hm hn,add_comm (total C.site m k),hg] at hx
  exact hx.unique (hr.combine hl ha.symm hb he.symm hf)

section Physical
variable {α : Type*} [Fintype α] [DecidableEq α] {C : Chain ι (Matrix α α ℂ)}

theorem Passes.solution (hp : C.Passes m n s) (hc : C.Compact) (hm : m ≤ n)
    (hs : C.Inside m n s) : C.Solves m n s :=
  Fundamental.solution (C.spin_total hm) (Fundamental.covariant_neg (C.vector_charge hm hs))
    (hc.charge m n s).closed (by rw [Fundamental.residual_neg,hp,neg_zero])

end Physical
end Chain
end Kpz.Yangian.Corrected
