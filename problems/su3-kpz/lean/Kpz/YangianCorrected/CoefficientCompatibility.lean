import Kpz.YangianCorrected.ShiftedActions

/-!
# The remaining scalar commutes with both levels

Suppose the defect at a given order is a multiple of the auxiliary
spin. The coefficient at the next order of the Serre identity
determines its commutator with the physical level-one generators.
The higher unknown coefficient does not contribute to the diagonal
of that relation.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]


variable {q j : Triple A} {X Y Z W : Block A}

def error (q j : Triple A) (X Y : Block A) := solved T (plus q j) (minus q j) X Y

theorem top_eq (R : Triple (Block A)) : top T R = leading R := by
  rw [top,spin.ef,leading,lie_sub,mixed,sym]

theorem top_diag (R : Triple (Block A)) : top T R 0 0 = 0 := by
  rw [top_eq,leading,h_lie]
  rfl

theorem middle_diag (q j : Triple A) (d : A) :
    middle T (plus q j) (minus q j) (scale d) 0 0 = 2 * ⁅d,j h⁆ := by
  have hn (x : Block A) : ⁅x,T (A:=A) f⁆ = -⁅T (A:=A) f,x⁆ := by rw [lie_skew]
  simp only [middle,sym,h_lie,hn,e_lie,f_lie,Matrix.sub_apply]
  simp only [scale,plus,minus,Pi.add_apply,Pi.sub_apply,lift,twist,two_mul]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.sub_apply,Matrix.add_apply]
  simp [T,scalar,Ring.lie_def]
  noncomm_ring

theorem covariant_error (hq : Spin q) (hj : Covariant q j)
    (hx : Invariant q X) (hy : Invariant q Y) : Covariant (total q) (error q j X Y) := by
  obtain ⟨ha,hb⟩ := covariant_actions hq hj
  exact (covariant_sub (covariant_right (total_T q) hx)
    (covariant_left (total_T q) hx)).add
    (covariant_sub (covariant_right ha hy) (covariant_left hb hy))

theorem add_correction (q j : Triple A) (X Y : Block A) (i : Axis) :
    error q j X Y i = error q j 0 Y i + ⁅T (A:=A) i, X⁆ := by
  simp only [error,solved,applyPair,Pi.add_apply,Ring.lie_def,mul_zero,zero_mul]
  abel

variable [Algebra ℂ A]

theorem obstruction (hq : Spin q) (hj : Covariant q j) (hs : residual q j = 0)
    (hy : Invariant q Y) (hz : Invariant q Z) (hw : Invariant q W)
    (hp : error q j Y Z = 0) (hr : error q j Z W = 0) (X : Block A) :
    leading (error q j X Y) = 0 := by
  rw [← top_eq]
  exact (actions hq hj hs).obstruction hy hz hw X hp hr

theorem commutes_level (hq : Spin q) (hj : Covariant q j) (hs : residual q j = 0)
    (hx : Invariant q X) (hy : Invariant q Y) (hz : Invariant q Z)
    (hp : error q j Y Z = 0) {d : A}
    (hd : ∀ i, ⁅q i,d⁆ = 0) (he : error q j X Y = scale d) :
    ∀ i, ⁅j i,d⁆ = 0 := by
  have hh := (actions hq hj hs).next hx hy hz hp
  have hg := congrArg (fun B : Block A => B 0 0) hh
  change top T _ 0 0 + middle T (plus q j) (minus q j) (error q j X Y) 0 0 = (0:A) at hg
  rw [he,top_diag,zero_add,middle_diag] at hg
  have ht : ⁅j h,d⁆ = 0 := by
    rw [← lie_skew,twice_cancel (hg.trans (mul_zero _).symm),neg_zero]
  have hz' (a : Axis) : ⁅⁅q a,j h⁆,d⁆ = 0 := by
    rw [lie_lie,ht,hd,lie_zero,lie_zero,sub_self]
  intro i
  cases i with
  | e =>
    have ha := hz' e
    rw [hj.eh,neg_lie,neg_eq_zero,two_mul,add_lie,← two_mul] at ha
    exact twice_cancel (ha.trans (mul_zero _).symm)
  | f =>
    have ha := hz' f
    rw [hj.fh,two_mul,add_lie,← two_mul] at ha
    exact twice_cancel (ha.trans (mul_zero _).symm)
  | h => exact ht

theorem prepare_coefficient (hq : Spin q) (hj : Covariant q j) (hs : residual q j = 0)
    (hy : Invariant q Y) (hz : Invariant q Z) (hw : Invariant q W)
    (hp : error q j Y Z = 0) (hr : error q j Z W = 0)
    (ht : ∀ i, tr (error q j 0 Y i) = 0) :
    let X := correction (error q j 0 Y)
    Invariant q X ∧ tr X = 0 ∧
      ∃ d : A, (∀ i, ⁅q i,d⁆ = 0) ∧ (∀ i, ⁅j i,d⁆ = 0) ∧ error q j X Y = scale d := by
  let R := error q j 0 Y
  have hc : Covariant (total q) R := covariant_error hq hj (by intro i; rw [lie_zero]) hy
  have hl : leading R = 0 := obstruction hq hj hs hy hz hw hp hr _
  have hx := invariant_correction hc ht hl
  have hd := charge_spin hc ht hl
  have he : error q j (correction R) Y = scale (charge R) :=
    funext fun i => (add_correction q j _ _ i).trans (resolve hc ht hl i)
  exact ⟨hx,correction_trace _,_,hd,commutes_level hq hj hs hx hy hz hp hd he,he⟩

end Fundamental
end Kpz.Yangian.Corrected
