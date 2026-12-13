module

public import Squeezing.VelocityPointerPlanar

@[expose] public section

/-!
# Estimating the spin before applying a pair of meters

To orient a Gibbs sample by measuring a purifying copy, we need to estimate
the components acting on the input of the meters. Here the first component
commutes with its own meter, while the second pays for the disturbance by
the first. This gives the same resolution as for the outgoing spins.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N w : ℕ} [NeZero w] {X Y H A Q : Op N}


theorem meter_commutes (p : Meter X) (i : Fin (3*w)) (v : Space N) :
    probe p.U i (X v) = X (probe p.U i v) := by
  have hp := p.turn_bound X
  rw [comm_eq X X,sub_self,norm_zero,mul_zero] at hp
  have hh := probe_backaction p.unit X w v
  rw [le_antisymm hp (norm_nonneg _),mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at hh
  have hz := le_antisymm ((Finset.single_le_sum (f := fun j : Fin (3*w) =>
    ‖comm X (probe p.U j) v‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hh)
    (sq_nonneg _)
  rw [sq_eq_zero_iff,norm_eq_zero,comm_eq,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    sub_eq_zero] at hz
  exact hz.symm

theorem before_x (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Outcome w, ‖joint p s j (X v) - (p.estimate j.1:ℂ) • joint p s j v‖^2 ≤
      48/(w:ℝ)^2 * ‖v‖^2 := by
  simp only [Fintype.sum_prod_type,joint,mul_apply_eq_comp,meter_commutes p,
    ←map_smul,←map_sub,probe_norm s.unit]
  simpa only [map_smul] using p.variance w v

theorem before_y (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Outcome w, ‖joint p s j (Y v) - (s.estimate j.2:ℂ) • joint p s j v‖^2 ≤
      2 * (48/(w:ℝ)^2 + (3*w*(2*‖comm X Y‖))^2) * ‖v‖^2 := by
  have he (j : Outcome w) :
      joint p s j (Y v) - (s.estimate j.2:ℂ) • joint p s j v =
      (Y (joint p s j v) - (s.estimate j.2:ℂ) • joint p s j v) -
        probe s.U j.2 (comm Y (probe p.U j.1) v) := by
    simp only [joint,mul_apply_eq_comp,comm_eq,sub_apply,map_sub,meter_commutes s]
    abel
  simp only [he]
  refine (Finset.sum_le_sum fun j _ => norm_diff _ _).trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,mul_assoc (2:ℝ) (_+_) _,add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (last_error p s w v) ?_) (by norm_num)
  simp only [Fintype.sum_prod_type,probe_norm s.unit]
  refine (probe_backaction p.unit Y w v).trans ?_
  rw [norm_flip X]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (p.turn_bound _) (by positivity)) 2) (sq_nonneg _)

theorem before_pair (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] (v : Space N) :
    2*((∑ j : Outcome w, ‖joint p s j (X v) - (p.estimate j.1:ℂ) • joint p s j v‖^2) +
      ∑ j : Outcome w, ‖joint p s j (Y v) - (s.estimate j.2:ℂ) • joint p s j v‖^2) ≤
      loss X Y w * ‖v‖^2 := by
  have h := add_le_add (before_x p s w v) (before_y p s w v)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold loss; ring)

theorem before_raising (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Outcome w, ‖joint p s j ((X+Complex.I • Y) v) - mark p s j • joint p s j v‖^2 ≤
      loss X Y w * ‖v‖^2 := by
  refine le_trans ?_ (before_pair p s w v)
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : joint p s j ((X+Complex.I • Y) v) - mark p s j • joint p s j v =
      (joint p s j (X v)-(p.estimate j.1:ℂ) • joint p s j v) +
        Complex.I • (joint p s j (Y v)-(s.estimate j.2:ℂ) • joint p s j v) := by
    rw [add_apply,smul_apply,map_add,map_smul,mark,add_smul,mul_smul,smul_sub]
    abel
  rw [he]
  refine (norm_pair _ _).trans_eq ?_
  rw [norm_smul,Complex.norm_I,one_mul]

theorem before_lowering (p : Meter X) (s : Meter Y) (hx : star X = X) (hy : star Y = Y)
    (w : ℕ) [NeZero w] (v : Space N) :
    ∑ j : Outcome w, ‖joint p s j (star (X+Complex.I • Y) v) -
      star (mark p s j) • joint p s j v‖^2 ≤ loss X Y w * ‖v‖^2 := by
  refine le_trans ?_ (before_pair p s w v)
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : joint p s j (star (X+Complex.I • Y) v) - star (mark p s j) • joint p s j v =
      (joint p s j (X v)-(p.estimate j.1:ℂ) • joint p s j v) +
        (-Complex.I) • (joint p s j (Y v)-(s.estimate j.2:ℂ) • joint p s j v) := by
    rw [star_plus,star_const,hx,hy,add_apply,smul_apply,map_add,map_smul,mark,
      Complex.star_def,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,
      add_smul,mul_smul,smul_sub]
    abel
  rw [he]
  refine (norm_pair _ _).trans_eq ?_
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul]


end Squeezing.Velocity.Pointer.Seed
