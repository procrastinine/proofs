import Kpz.YangianCorrected.Convolution
import Kpz.YangianCorrected.Interval

/-!
# Intertwining a coproduct on two physical factors

When one auxiliary line passes through two independent systems, the
level-one action after the first passage can be decomposed in a second
way. This yields the two-sided intertwining equation for the product.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

open Finset
variable {q j p l : Triple A} {M N : ℕ → Block A}

def joint (q j p l : Triple A) := j+l+twist q p

def Passive (M : ℕ → Block A) (p : Triple A) := ∀ n i, ⁅lift p i,M n⁆ = 0

theorem Passive.lifted (hm : Passive M p) (n : ℕ) (i : Axis) (a b : Fin 2) :
    ⁅p i,M n a b⁆ = 0 := by
  rw [← scalar_comm]
  exact congrArg (fun X : Block A => X a b) (hm n i)

theorem Passive.twisted (hp : Passive M p) (n : ℕ) (hi : Invariant q (M n)) (i : Axis) :
    ⁅twist (total q) (lift p) i,M n⁆ = 0 := by
  cases i <;> simp only [twist,two_mul,add_lie,sub_lie,prod_lie,hp n _,hi _,mul_zero,zero_mul,
    sub_zero,add_zero]

theorem joint_lift (q j p l : Triple A) :
    lift (joint q j p l) = lift j + lift l + twist (lift q) (lift p) := by
  funext i
  cases i <;> simp only [lift,joint,twist,Pi.add_apply,diag_scalar,map_add,map_sub,map_mul,map_ofNat]

theorem join_plus (q j p l : Triple A) :
    plus (q+p) (joint q j p l) = plus q j + (lift l + twist (total q) (lift p)) := by
  rw [plus,plus,joint_lift,total,twist_add_left]
  have he : twist T (lift (q+p)) = twist T (lift q) + twist T (lift p) := by
    funext i
    cases i <;> simp only [twist,lift,Pi.add_apply,scalar_add] <;> noncomm_ring
  rw [he]
  abel

theorem cross_twist (h : Apart q p) :
    twist (lift p) (lift q) = -twist (lift q) (lift p) := by
  apply flip_twist
  intro i k
  rw [lift,lift,scalar_lie,h.symm i k,scalar_zero]

theorem join_middle (j l : Triple A) (h : Apart q p) :
    minus q j + (lift l + twist (total q) (lift p)) =
      plus p l + (lift j - twist (total p) (lift q)) := by
  rw [minus,plus,total,total,twist_add_left,twist_add_left,cross_twist h]
  abel

theorem join_minus (j l : Triple A) (h : Apart q p) :
    minus (q+p) (joint q j p l) = minus p l + (lift j - twist (total p) (lift q)) := by
  rw [minus,minus,joint_lift,total,twist_add_left,cross_twist h]
  have he : twist T (lift (q+p)) = twist T (lift q) + twist T (lift p) := by
    funext i
    cases i <;> simp only [twist,lift,Pi.add_apply,scalar_add] <;> noncomm_ring
  rw [he]
  abel

theorem augment {S U V W : Triple (Block A)} {X Y : Block A}
    (he : solved S U V X Y = 0) (hw : ∀ i, ⁅W i,Y⁆ = 0) :
    solved S (U+W) (V+W) X Y = 0 := by
  funext i
  have hh := congrFun he i
  simp only [solved,applyPair,Pi.add_apply,Pi.zero_apply] at hh ⊢
  linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) hh + hw i

theorem convolution_solved {S U V W : Triple (Block A)}
    (hm : ∀ i, solved S U V (M i) (lag M i) = 0)
    (hn : ∀ i, solved S V W (N i) (lag N i) = 0) (n : ℕ) (hn' : 0 < n) :
    solved S U W (convolution M N n) (lag (convolution M N) n) = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
  funext i
  have ht := convolution_chain (S i) (U i) (V i) (W i) M N n
  change convolution (fun k => solved S U V (M k) (lag M k) i) N (n+1) +
      convolution M (fun k => solved S V W (N k) (lag N k) i) (n+1) =
      solved S U W (convolution M N (n+1)) (lag (convolution M N) (n+1)) i at ht
  rw [← ht]
  simp [hm,hn,convolution]

theorem Intertwiner.combine (hm : Intertwiner q j M) (hn : Intertwiner p l N)
    (ha : Apart q p) (hp : Passive M p) (hl : Passive M l) (hq : Passive N q) (hj : Passive N j) :
    Intertwiner (q+p) (joint q j p l) (convolution M N) := by
  have hb : convolution M N 0 = 1 := by simp [convolution,hm.base,hn.base]
  refine ⟨hb,?_,?_⟩
  · intro n i
    have ht (k) : ⁅total (q+p) i,M k⁆ = 0 := by
      have hu : total (q+p) i = total q i + lift p i := by
        simp only [total,lift,Pi.add_apply,scalar_add,add_assoc]
      rw [hu,add_lie,hm.invariant k i,hp k i,zero_add]
    have hv (k) : ⁅total (q+p) i,N k⁆ = 0 := by
      have hu : total (q+p) i = total p i + lift q i := by
        simp only [total,lift,Pi.add_apply,scalar_add]
        abel
      rw [hu,add_lie,hn.invariant k i,hq k i,zero_add]
    rw [convolution,Ring.lie_def,mul_sum,sum_mul,← sum_sub_distrib]
    exact sum_eq_zero fun k _ => by rw [← Ring.lie_def,lie_prod,ht,hv,mul_zero,zero_mul,zero_add]
  · intro n
    cases n with
    | zero => rw [hb,lag,error_one]
    | succ n =>
      rw [error,join_plus,join_minus _ _ ha]
      apply convolution_solved (V:=minus q j + (lift l + twist (total q) (lift p))) _ _ _ (by omega)
      · intro k
        apply augment (hm.intertwines k)
        cases k with
        | zero => intro i; rw [lag,lie_zero]
        | succ k =>
          intro i
          rw [lag,Pi.add_apply,add_lie,hl k i,hp.twisted k (hm.invariant k),zero_add]
      · intro k
        rw [join_middle _ _ ha]
        apply augment (hn.intertwines k)
        cases k with
        | zero => intro i; rw [lag,lie_zero]
        | succ k =>
          intro i
          rw [lag,Pi.sub_apply,sub_lie,hj k i,hq.twisted k (hn.invariant k),sub_zero]

end Fundamental
end Kpz.Yangian.Corrected
