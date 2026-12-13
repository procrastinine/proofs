module

public import Squeezing.VelocityPointerResolvent

@[expose] public section

/-!
# Sequential readout of two spin components

After a second measurement of Y the estimate of X has two contributions
to its error. One is the original resolution of the pointer and the other
is the disturbance due to Y. Both estimates are uniform in the input vector.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N w : ℕ} [NeZero w] {X Y : Op N}

abbrev Outcome (w : ℕ) := Fin (3*w) × Fin (3*w)

def joint (p : Meter X) (s : Meter Y) (j : Outcome w) :=
  probe s.U j.2 * probe p.U j.1

def discard (p : Meter X) (s : Meter Y) (j : Outcome w) :=
  orbit s.U j.2 * orbit p.U j.1

def mark (p : Meter X) (s : Meter Y) (j : Outcome w) : ℂ :=
  p.estimate j.1 + Complex.I * s.estimate j.2

theorem double_channel (p : Meter X) (s : Meter Y) (T : Op N) (w : ℕ) [NeZero w] :
    ∑ j : Outcome w, star (joint p s j)*T*joint p s j =
      ∑ j : Outcome w, star (discard p s j)*T*discard p s j := by
  have he (A B : Op N) : star (A*B)*T*(A*B) = star B*(star A*T*A)*B := by
    rw [star_mul]
    simp only [mul_assoc]
  simp only [Fintype.sum_prod_type,joint,discard,he,←Finset.sum_mul,←Finset.mul_sum,
    probe_channel]

theorem normalized (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] :
    ∑ j : Outcome w, star (discard p s j)*discard p s j = 1 := by
  have he (A B : Op N) : star (A*B)*(A*B) = star B*(star A*A)*B := by
    rw [star_mul]
    simp only [mul_assoc]
  simp only [Fintype.sum_prod_type,discard,he,←Finset.sum_mul,←Finset.mul_sum,
    orbit_complete s.unit,mul_one,orbit_complete p.unit]

theorem norm_pair (x y : Space N) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (by nlinarith [sq_nonneg (‖x‖-‖y‖)])

theorem norm_diff (x y : Space N) : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  simpa only [sub_eq_add_neg,norm_neg] using norm_pair x (-y)

theorem last_error (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Outcome w, ‖Y (joint p s j v) - (s.estimate j.2:ℂ) • joint p s j v‖^2 ≤
      48/(w:ℝ)^2 * ‖v‖^2 := by
  simp only [Fintype.sum_prod_type,joint,mul_apply_eq_comp]
  conv_rhs => rw [←probe_norm p.unit w v,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => s.variance w _

theorem first_error (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Outcome w, ‖X (joint p s j v) - (p.estimate j.1:ℂ) • joint p s j v‖^2 ≤
      2 * (48/(w:ℝ)^2 + (3*w*(2*‖comm X Y‖))^2) * ‖v‖^2 := by
  let A (i : Fin (3*w)) := probe p.U i v
  let D (i : Fin (3*w)) := X (A i) - (p.estimate i:ℂ) • A i
  have he (i j : Fin (3*w)) : X (joint p s (i,j) v) - (p.estimate i:ℂ) • joint p s (i,j) v =
      probe s.U j (D i) + comm X (probe s.U j) (A i) := by
    simp only [joint,mul_apply_eq_comp,D,A,comm_eq,map_sub,map_smul,sub_apply]
    abel
  have hh (i : Fin (3*w)) :
      ∑ j : Fin (3*w), ‖probe s.U j (D i) + comm X (probe s.U j) (A i)‖^2 ≤
        2*(‖D i‖^2 + (3*w*(2*‖comm X Y‖))^2 * ‖A i‖^2) := by
    refine (Finset.sum_le_sum (fun _ _ => norm_pair _ _)).trans ?_
    rw [←Finset.mul_sum,Finset.sum_add_distrib,probe_norm s.unit]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply add_le_add_right
    refine (probe_backaction s.unit X w (A i)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (s.turn_bound _) (by positivity)) 2) (sq_nonneg _)
  simp only [Fintype.sum_prod_type,he]
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  unfold D A
  rw [probe_norm p.unit,mul_assoc (2:ℝ) (_+_) _,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (p.variance w v) _) (by norm_num)

def loss (X Y : Op N) (w : ℕ) :=
  288/(w:ℝ)^2 + 4*(3*w*(2*‖comm X Y‖))^2

theorem loss_nonneg (X Y : Op N) (w : ℕ) : 0 ≤ loss X Y w := by unfold loss; positivity

theorem both_error (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] (v : Space N) :
    2*((∑ j : Outcome w, ‖X (joint p s j v) - (p.estimate j.1:ℂ) • joint p s j v‖^2) +
      ∑ j : Outcome w, ‖Y (joint p s j v) - (s.estimate j.2:ℂ) • joint p s j v‖^2) ≤
      loss X Y w * ‖v‖^2 := by
  have h := add_le_add (first_error p s w v) (last_error p s w v)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold loss; ring)

theorem raising_error (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Outcome w, ‖(X + Complex.I • Y) (joint p s j v) - mark p s j • joint p s j v‖^2 ≤
      loss X Y w * ‖v‖^2 := by
  refine le_trans ?_ (both_error p s w v)
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let u := joint p s j v
  have he : (X + Complex.I • Y) u - mark p s j • u =
      (X u-(p.estimate j.1:ℂ) • u) + Complex.I • (Y u-(s.estimate j.2:ℂ) • u) := by
    rw [add_apply,smul_apply,mark,add_smul,mul_smul,smul_sub]
    abel
  rw [he]
  refine (norm_pair _ _).trans_eq ?_
  rw [norm_smul,Complex.norm_I,one_mul]

theorem lowering_error (p : Meter X) (s : Meter Y) (hx : star X = X) (hy : star Y = Y)
    (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Outcome w, ‖star (X + Complex.I • Y) (joint p s j v) -
        star (mark p s j) • joint p s j v‖^2 ≤ loss X Y w * ‖v‖^2 := by
  refine le_trans ?_ (both_error p s w v)
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let u := joint p s j v
  have he : star (X + Complex.I • Y) u - star (mark p s j) • u =
      (X u-(p.estimate j.1:ℂ) • u) + (-Complex.I) • (Y u-(s.estimate j.2:ℂ) • u) := by
    rw [star_plus,star_const,hx,hy,add_apply,smul_apply,mark,Complex.star_def,
      map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,add_smul,
      mul_smul,smul_sub]
    abel
  rw [he]
  refine (norm_pair _ _).trans_eq ?_
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul]

end Squeezing.Velocity.Pointer
