import Kpz.YangianCorrected.SerreCoefficients

/-!
# The two coproduct orders with an auxiliary doublet

The three shifted Serre equations are consequences of the physical
Serre equation alone, by the finite coproduct computation.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]


theorem diag_scalar (a : A) : scalar a = Matrix.scalar (Fin 2) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar,Matrix.scalar_apply]

theorem lift_covariant {q j : Triple A} (hj : Covariant q j) :
    Covariant (lift q) (lift j) := by
  constructor <;> simp only [lift,scalar_lie,hj.ee,hj.ef,hj.eh,hj.fe,hj.ff,hj.fh,hj.he,hj.hf,hj.hh] <;>
    simp only [diag_scalar,map_mul,map_ofNat,map_neg,map_zero]

theorem lift_residual {q j : Triple A} (hs : residual q j = 0) :
    residual (lift q) (lift j) = 0 := by
  have h := congrArg (Matrix.scalar (Fin 2)) hs
  simpa only [residual,lift,diag_scalar,Ring.lie_def,map_sub,map_mul,map_ofNat,map_zero] using h

theorem negative {t : Triple A} (h : Spin t) : Covariant t (-t) := by
  constructor <;> simp only [Pi.neg_apply,lie_neg,h.ee,h.ef,h.eh,h.fe,h.ff,h.fh,h.he,h.hf,h.hh,neg_zero]
    <;> noncomm_ring

theorem flip_twist {p q : Triple A} (hp : Apart p q) : twist p q = -twist q p := by
  ext a
  cases a <;> simp only [twist,Pi.neg_apply,hp.mul] <;> noncomm_ring

theorem eval_self {t : Triple A} (h : Spin t) : residual t t = 0 := by
  simp [residual,h.ef]

theorem eval_neg {t : Triple A} (h : Spin t) : residual t (-t) = 0 := by
  simp [residual,lie_neg,neg_lie,h.ef]

theorem shifted_pair {t q y j : Triple A} (ht : Spin t) (hq : Spin q) (hy : Covariant t y)
    (hj : Covariant q j) (hu : residual t y = 0) (hv : residual q j = 0)
    (a : Apart t q) (b : Apart y q) (c : Apart t j) (d : Apart y j) :
    residual (t+q) (j+twist t q+y) = 0 ∧ residual (t+q) (j-twist t q+y) = 0 := by
  have he := residual_union ht hq hy hj a b c d
  have hf := residual_union hq ht hj hy a.symm c.symm b.symm d.symm
  rw [hu,hv,zero_add,add_comm y,add_right_comm j] at he
  rw [hu,hv,zero_add,add_comm q,flip_twist a.symm,add_right_comm j,← sub_eq_add_neg] at hf
  exact ⟨he,hf⟩

theorem actions {q j : Triple A} (hq : Spin q) (hj : Covariant q j) (hs : residual q j = 0) :
    ThreeShifts (total q) T (plus q j) (minus q j) := by
  have a := separate q
  have b := separate j
  have hs' := lift_residual hs
  have hq' := lift_covariant hq
  have hj' := lift_covariant hj
  have h₁ := shifted_pair spin hq' spin hj' (eval_self spin) hs' a a b b
  have h₀ := shifted_pair spin hq' (covariant_zero T) hj'
    (by simp [residual]) hs' a (by intro i k; simp) b (by intro i k; simp)
  have h₂ := shifted_pair spin hq' (negative spin) hj' (eval_neg spin) hs'
    a (by intro i k; simp [neg_lie,a i k]) b (by intro i k; simp [neg_lie,b i k])
  rw [add_zero,add_zero] at h₀
  rw [← sub_eq_add_neg,← sub_eq_add_neg] at h₂
  exact ⟨spin,h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2⟩

theorem covariant_actions {q j : Triple A} (hq : Spin q) (hj : Covariant q j) :
    Covariant (total q) (plus q j) ∧ Covariant (total q) (minus q j) := by
  have ht := Covariant.twist spin (lift_covariant hq) (separate q)
  have hj' : Covariant (total q) (lift j) := by
    rw [total,add_comm]
    exact (lift_covariant hj).enlarge (separate j)
  exact ⟨hj'.add ht,covariant_sub hj' ht⟩

end Fundamental
end Kpz.Yangian.Corrected
