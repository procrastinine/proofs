import Kpz.Yangian.AuxProjection
import Kpz.Yangian.YangBaxter

/-!
# Yang--Baxter for a reducible auxiliary spin

A scalar joint commutant of the spin and level-one generators suffices
on the first site. We take a line of physical rapidities through the
prescribed pair and impose the partial trace constraint along this line.
The pencil of linear equations then kills the difference of the two
braids, including at exceptional parameters by continuity.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.AuxiliarySpin

variable {N : ℕ} {G : LieAlg N}
  {ι κ ρ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
  [Nonempty ι] [Nonempty κ] [Nonempty ρ]
  {T J : Fin N → Mat ι} {B : Rep G κ} {C : Rep G ρ}
  {L : ℝ → PairM ι κ} {R : ℝ → PairM ι ρ} {M : ℝ → PairM κ ρ}

theorem on_line {v w : ℝ}
    (hc : ∀ Z : Mat ι, (∀ a, Commute Z (T a)) → (∀ a, Commute Z (J a)) →
      ∃ z : ℂ, Z = z • 1)
    (cl : Continuous L) (cr : Continuous R) (cm : Continuous M)
    (hl : ∀ t, Exchange T J B 0 (v+t) (L t))
    (hr : ∀ t, Exchange T J C 0 (w+2*t) (R t))
    (hm : ∀ t, GateAt B C ((v+t)-(w+2*t)) (M t)) :
    ∀ t, braidDiff (L t) (R t) (M t) = 0 := by
  let X := fun a => linear T J B C 0 v w a + turns T B C a
  let Y := fun a => linear T J B C 0 v w a - turns T B C a
  have h := continuous_intertwiner_zero_with (X := X) (Y := Y)
    (project T J B C v w) (separate T J B C v w hc)
    (braidDiff_continuous cl cr cm)
    (fun t => project_zero _ _ _ _ _ _ _ t fun a => (intertwine (hl t) (hr t) (hm t) a).2)
    (fun t => trace_braidDiff _ _ _) (fun t a => (intertwine (hl t) (hr t) (hm t) a).1)
    (by
      intro t a
      have he := (intertwine (hl t) (hr t) (hm t) a).2
      rw [linear_shift, add_right_comm, add_sub_right_comm] at he
      exact he)
  exact congrFun h

theorem yang_baxter
    (hc : ∀ Z : Mat ι, (∀ a, Commute Z (T a)) → (∀ a, Commute Z (J a)) →
      ∃ z : ℂ, Z = z • 1)
    (cl : Continuous L) (cr : Continuous R) (cm : Continuous M)
    (hl : ∀ u v, Exchange T J B u v (L (u-v)))
    (hr : ∀ u v, Exchange T J C u v (R (u-v)))
    (hm : ∀ v, GateAt B C v (M v)) (u v w : ℝ) :
    emb12 (L (u-v)) * emb13 (R (u-w)) * emb23 (M (v-w)) =
    emb23 (M (v-w)) * emb13 (R (u-w)) * emb12 (L (u-v)) := by
  have h := on_line (v := v-u) (w := w-u)
    (L := fun t => L (0-(v-u+t))) (R := fun t => R (0-(w-u+2*t)))
    (M := fun t => M ((v-u+t)-(w-u+2*t))) hc
    (cl.comp (by fun_prop)) (cr.comp (by fun_prop)) (cm.comp (by fun_prop))
    (fun _ => hl _ _) (fun _ => hr _ _) (fun _ => hm _) 0
  simpa only [add_zero, mul_zero, zero_sub, neg_sub, sub_sub_sub_cancel_right,
    braidDiff, sub_eq_zero] using h

end Kpz.Yangian.AuxiliarySpin

