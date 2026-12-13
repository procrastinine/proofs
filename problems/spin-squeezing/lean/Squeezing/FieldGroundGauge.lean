module

public import Squeezing.FieldGroundPattern
public import Squeezing.ChargeWave

@[expose] public section

/-!
# Diagonal rotations and the physical readout

Conjugating the Hamiltonian by a configuration-dependent phase does
not rotate the applied field. In the original basis it is therefore
the field operator that changes. The charge is unchanged in either
basis, which allows an axial moment estimate to determine a physical
readout in the rotated model.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange ChargeWave Conjecture
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {h e : ℝ} {ψ : Space N}

def gauge (f : Config N → ℝ) : Op N := diagonal (fun x => phase (f x))

def dressed (f : Config N → ℝ) (H : Op N) : Op N := gauge f * H * gauge (-f)

variable (f : Config N → ℝ)

theorem gauge_comp (g : Config N → ℝ) (v : Space N) :
    gauge f (gauge g v) = gauge (f+g) v := by
  apply PiLp.ext
  intro x
  change phase (f x) * (phase (g x) * v x) = phase (f x + g x) * v x
  rw [phase_add,mul_assoc]

theorem gauge_zero (v : Space N) : gauge 0 v = v := by
  apply PiLp.ext
  intro x
  change phase 0 * v x = v x
  simp [phase]

theorem gauge_cancel (v : Space N) : gauge (-f) (gauge f v) = v := by
  rw [gauge_comp,neg_add_cancel,gauge_zero]

theorem gauge_inverse (v : Space N) : gauge f (gauge (-f) v) = v := by
  rw [gauge_comp,add_neg_cancel,gauge_zero]

theorem gauge_norm (v : Space N) : ‖gauge f v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [gauge,diagonal_apply,norm_mul,norm_phase,one_mul]

theorem gauge_inner (u v : Space N) : inner ℂ (gauge f u) (gauge f v) = inner ℂ u v := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  change (phase (f x) * v x) * star (phase (f x) * u x) = v x * star (u x)
  rw [star_mul]
  have hp : phase (f x) * star (phase (f x)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,norm_phase]
    norm_num
  linear_combination (v x * star (u x)) * hp

theorem gauge_charge (v : Space N) : jz N (gauge f v) = gauge f (jz N v) := by
  apply PiLp.ext
  intro x
  exact mul_left_comm ..

theorem dressed_apply (A : Op N) (v : Space N) :
    dressed f A v = gauge f (A (gauge (-f) v)) := rfl

theorem dressed_action (A : Op N) (v : Space N) :
    dressed f A (gauge f v) = gauge f (A v) := by
  rw [dressed_apply,gauge_cancel]

theorem dressed_form (A : Op N) (v : Space N) :
    expval (dressed f A) v = expval A (gauge (-f) v) := by
  rw [expval,dressed_apply,←gauge_inner (-f),gauge_cancel]
  rfl

theorem dressed_hermitian (hs : H.toLinearMap.IsSymmetric) :
    (dressed f H).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℂ (dressed f H u) v = inner ℂ u (dressed f H v)
  rw [dressed_apply,dressed_apply,←gauge_inner (-f),←gauge_inner (-f) u,
    gauge_cancel,gauge_cancel]
  exact hs _ _

theorem dressed_comm (A : Op N) :
    comm (jz N) (dressed f A) = dressed f (comm (jz N) A) := by
  apply ContinuousLinearMap.ext
  intro v
  change jz N (gauge f (A (gauge (-f) v))) - gauge f (A (gauge (-f) (jz N v))) =
    gauge f (jz N (A (gauge (-f) v)) - A (jz N (gauge (-f) v)))
  rw [map_sub,gauge_charge,gauge_charge]

theorem dressed_charge (hc : Commute H (jz N)) : Commute (dressed f H) (jz N) := by
  apply ContinuousLinearMap.ext
  intro v
  have ht : H (jz N (gauge (-f) v)) = jz N (H (gauge (-f) v)) :=
    congrArg (fun A : Op N => A (gauge (-f) v)) hc.eq
  change gauge f (H (gauge (-f) (jz N v))) = jz N (gauge f (H (gauge (-f) v)))
  rw [gauge_charge,←ht,gauge_charge]

theorem dressed_frequency :
    comm (jz N) (comm (jz N) (dressed f (jx N))) = dressed f (jx N) := by
  rw [dressed_comm,dressed_comm,spin_frequency]

theorem dressed_x_norm : ‖dressed f (jx N)‖ ≤ N/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [dressed_apply,gauge_norm]
  simpa only [gauge_norm] using! ((jx N).le_opNorm (gauge (-f) v)).trans
    (mul_le_mul_of_nonneg_right (jx_norm N) (norm_nonneg _))

theorem dressed_ground (gs : Ground H e ψ) :
    Ground (dressed f H) e (gauge f ψ) := by
  refine ⟨dressed_hermitian f gs.symmetric, by rw [gauge_norm,gs.unit],?_,?_⟩
  · rw [dressed_action,gs.eigen,map_smul]
  · intro v
    rw [dressed_form]
    simpa only [gauge_norm] using gs.minimum (gauge (-f) v)

theorem dressed_field (A : Op N) (h : ℝ) :
    dressed (-f) (field (dressed f A) (jx N) h) = field A (dressed (-f) (jx N)) h := by
  apply ContinuousLinearMap.ext
  intro v
  rw [dressed_apply, neg_neg]
  change gauge (-f) (dressed f A (gauge f v) - (h:ℂ) • jx N (gauge f v)) =
    A v - (h:ℂ) • dressed (-f) (jx N) v
  rw [dressed_action,map_sub,map_smul,gauge_cancel,dressed_apply,neg_neg]

theorem dressed_pullback (gs : Ground (field (dressed f H) (jx N) h) e ψ) :
    Ground (field H (dressed (-f) (jx N)) h) e (gauge (-f) ψ) := by
  have h₀ := dressed_ground (-f) gs
  rwa [dressed_field] at h₀

theorem dressed_magnetization (ψ : Space N) :
    expval (dressed (-f) (jx N)) (gauge (-f) ψ) = expval (jx N) ψ := by
  rw [expval,dressed_action,gauge_inner]
  rfl

theorem dressed_sx (i : Fin N) (v : Space N) (x : Config N) :
    dressed f (sx i) v x = phase (f x-f (ChainOperators.flip i x)) * (sx i v x) := by
  change phase (f x) * ((1/2:ℂ) * (phase (-f (ChainOperators.flip i x))*v (ChainOperators.flip i x))) =
    phase (f x-f (ChainOperators.flip i x)) * ((1/2:ℂ)*v (ChainOperators.flip i x))
  rw [sub_eq_add_neg,phase_add]
  ring

theorem dressed_site_bound (i : Fin N) {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ x, |f x-f (ChainOperators.flip i x)| ≤ d) :
    ‖dressed f (sx i) - sx i‖ ≤ d/2 := by
  let R (x : Config N) := phase (f x-f (ChainOperators.flip i x)) - 1
  have he : dressed f (sx i) - sx i = diagonal R * sx i := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro x
    change dressed f (sx i) v x - sx i v x = R x * sx i v x
    rw [dressed_sx]
    unfold R
    ring
  have hR : ‖diagonal R‖ ≤ d := by
    apply diagonal_norm _ _ hd
    intro x
    have h := phase_lipschitz (f x-f (ChainOperators.flip i x)) 0
    rw [show phase 0 = 1 by simp [phase],sub_zero] at h
    exact h.trans (hf x)
  rw [he]
  have h := (norm_mul_le (diagonal R) (sx i)).trans
    (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  rwa [sx_norm,mul_one_div] at h

theorem dressed_sum : dressed f (jx N) = ∑ i, dressed f (sx i) := by
  simp only [dressed,jx,Finset.mul_sum,Finset.sum_mul]

theorem dressed_close {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ i x, |f x-f (ChainOperators.flip i x)| ≤ d) :
    ‖dressed f (jx N)-jx N‖ ≤ d/2*N := by
  rw [dressed_sum,jx,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => dressed_site_bound f i hd (hf i))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_comm (N:ℝ)] using! h

end Squeezing.FieldGround
