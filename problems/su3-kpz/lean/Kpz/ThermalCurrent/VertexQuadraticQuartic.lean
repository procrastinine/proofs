import Kpz.ThermalCurrent.VertexQuadraticWeights

/-!
# The two local identities for a quadratic gate

The contracted raising map changes the sign of the shifted spin
coupling. Two consecutive raising maps have zero product. On each
summand its square contributions from the two neighboring levels
give the prescribed quartic polynomial.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Casimir
open Reduction PairSpectrum

namespace ShortRoot

variable {Z Z' Z'' : Stage G} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}

open Quadratic

namespace Ladder

variable (T : Ladder V h)

lemma anti (s j : ℕ) : T.W (j+1) * T.F s j + T.F s j * T.W j = 0 := by
  have hu : T.W (j+1) * T.target j = (-(width j h):ℂ) • T.target j := by
    rw [W,target,block,Modes.spin_right,Modes.value,(T.link j).finish]
    simp [Chain.mode,width]
    congr 1
    ring
  have hl : T.origin j * T.W j = (width j h:ℂ) • T.origin j := by
    rw [W,origin,block,Modes.spin_left,Modes.value,(T.link j).start]
    rfl
  calc
    _ = T.W (j+1) * (T.target j * T.F s j) + T.F s j * T.origin j * T.W j := by
      rw [T.F_dst,T.F_src]
    _ = 0 := by
      rw [← Matrix.mul_assoc,hu,Matrix.smul_mul,T.F_dst,Matrix.mul_assoc,hl,
        Matrix.mul_smul,T.F_src,neg_smul,neg_add_cancel]

lemma F_two (s j : ℕ) : T.F s (j+1) * T.F s j = 0 := by
  have ht : T.origin (j+1) * T.target j = 0 := by
    apply (T.modes (j+1)).P.orth
    intro he
    have hh := congrArg (T.modes (j+1)).f he
    rw [(T.link (j+1)).start,(T.link j).finish] at hh
    exact (by decide : (0:Fin 3) ≠ 2) hh
  calc
    _ = T.F s (j+1) * T.origin (j+1) * (T.target j * T.F s j) := by rw [T.F_src,T.F_dst]
    _ = 0 := by rw [Matrix.mul_assoc,← Matrix.mul_assoc (T.origin _),ht,Matrix.zero_mul,
      Matrix.mul_zero]

lemma first_sum (s : ℕ) :
    (T.F s 0)ᴴ * T.F s 0 = quarticMatrix s h (T.W 0) := by
  rw [T.F_from (Nat.zero_le _)]
  let M := T.modes 0
  have eq (i : M.F) : i = (T.link 0).i := M.f.injective
    ((M.zero rfl i).trans (T.link 0).start.symm)
  apply M.P.blocks_ext
  intro i j
  rw [eq i,eq j]
  have hh : T.W 0 * T.origin 0 = (width 0 h:ℂ) • T.origin 0 := by
    rw [W,origin,block,Modes.spin_right,Modes.value,(T.link 0).start]
    rfl
  change T.origin 0 * _ * T.origin 0 = T.origin 0 * _ * T.origin 0
  rw [Matrix.mul_assoc,Matrix.mul_assoc (T.origin _) (quarticMatrix _ _ _),
    quartic_apply s h hh,Matrix.smul_mul,
    show T.origin 0 * T.origin 0 = T.origin 0 from M.P.idem _]

lemma next_sum {j s : ℕ} (hj : j+1 ≤ s) :
    (T.F s (j+1))ᴴ * T.F s (j+1) + T.F s j * (T.F s j)ᴴ =
      quarticMatrix s h (T.W (j+1)) := by
  rw [T.F_from hj,T.F_to ((Nat.le_succ j).trans hj)]
  let M := T.modes (j+1)
  have he (i : M.F) :
      ((quartic s h (width (j+1) h):ℂ) • T.origin (j+1) +
        (quartic s h (width j h):ℂ) • T.target j) * M.P.P i =
      quarticMatrix s h (T.W (j+1)) * M.P.P i := by
    let k := (T.link (j+1)).i
    let l := (T.link j).j
    have hk : M.f k = 0 := (T.link (j+1)).start
    have hl : M.f l = 2 := (T.link j).finish
    change ((quartic s h (width (j+1) h):ℂ) • M.P.P k +
        (quartic s h (width j h):ℂ) • M.P.P l) * M.P.P i =
      quarticMatrix s h M.spin * M.P.P i
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,quartic_apply s h (M.spin_right i)]
    have hkl : k ≠ l := fun h => (by decide : (0:Fin 3) ≠ 2)
      (hk.symm.trans ((congrArg M.f h).trans hl))
    by_cases hki : k=i
    · subst i
      rw [M.P.idem,M.P.orth l k hkl.symm,smul_zero,add_zero,Modes.value,hk]
      rfl
    by_cases hli : l=i
    · subst i
      have hv : M.value l = -width j h := by
        rw [Modes.value,hl]
        simp [Chain.mode,width]
        ring
      rw [M.P.idem,M.P.orth k l hkl,smul_zero,zero_add,hv]
      simp only [quartic,neg_sq]
    have hv : M.value i = h/6 := by
      have hu : M.f i ≠ 0 := fun h => hki (M.f.injective (hk.trans h.symm))
      have hw : M.f i ≠ 2 := fun h => hli (M.f.injective (hl.trans h.symm))
      rw [Modes.value,show M.f i = 1 by omega]
      rfl
    rw [M.P.orth k i hki,M.P.orth l i hli,hv]
    simp [quartic]
  exact M.P.blocks_ext fun i k => by rw [Matrix.mul_assoc,he,← Matrix.mul_assoc]

end Ladder
end ShortRoot
end Kpz.ThermalCurrent
