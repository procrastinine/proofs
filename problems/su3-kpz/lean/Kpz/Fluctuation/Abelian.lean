import Kpz.Fluctuation.Commutant

/-!
# Commutativity of the observable algebra

The constant vector is cyclic for the test multipliers. Consequently
a pairing against this vector is continuous in both factors for the
Hilbert norm. Symmetry of the pairing extends from test multipliers
to all operators commuting with them.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

lemma observable_bound (ha : A ∈ observables d) (v : Space d) :
    ‖⟪unitVec d,A v⟫_ℂ‖ ≤ ‖v‖ * ‖A (unitVec d)‖ := by
  refine DenseRange.induction_on (realize_dense d) v
    (isClosed_le (by fun_prop) (by fun_prop)) fun x => ?_
  have hn : ‖multiplier (adj x) (unitVec d)‖ = ‖realize d x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have he := multiplier_inner x (multiplier (adj x) (unitVec d)) (unitVec d)
    rw [← operator_mul,multiplier_commute,operator_mul,unitVec,multiplier_vacuum] at he
    rw [← multiplier_star,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left,multiplier_vacuum,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
    simpa only [unitVec,← multiplier_star,ContinuousLinearMap.star_eq_adjoint,
      ← RCLike.ofReal_pow,RCLike.ofReal_re] using (congrArg (RCLike.re (K:=ℂ)) he).symm
  rw [observable_test ha]
  rw [← multiplier_star,ContinuousLinearMap.star_eq_adjoint] at hn
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hn])

lemma observable_symmetry (ha : A ∈ observables d) (hb : B ∈ observables d) :
    ⟪unitVec d,A (B (unitVec d))⟫_ℂ = ⟪unitVec d,B (A (unitVec d))⟫_ℂ := by
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp (realize_dense d (B (unitVec d)))
  choose x hx using hw
  have hx : Tendsto (fun i => realize d (x i)) atTop (𝓝 (B (unitVec d))) :=
    hl.congr fun i => (hx i).symm
  have h₁ : Tendsto (fun i => ⟪unitVec d,A (realize d (x i))⟫_ℂ) atTop
      (𝓝 ⟪unitVec d,A (B (unitVec d))⟫_ℂ) :=
    tendsto_const_nhds.inner ((A.continuous.tendsto _).comp hx)
  have h₂ : Tendsto (fun i => ⟪unitVec d,A (realize d (x i))⟫_ℂ) atTop
      (𝓝 ⟪unitVec d,B (A (unitVec d))⟫_ℂ) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh := (tendsto_iff_dist_tendsto_zero.mp hx).const_mul ‖A (unitVec d)‖
    rw [mul_zero] at hh
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hh
    rw [dist_eq_norm,dist_eq_norm,observable_test ha,← inner_sub_right]
    have h := observable_bound ((observables d).sub_mem (test_observable (x i)) hb)
      (A (unitVec d))
    simp only [sub_apply,unitVec,multiplier_vacuum] at h
    exact h
  exact tendsto_nhds_unique h₁ h₂

theorem observable_commute (ha : A ∈ observables d) (hb : B ∈ observables d) :
    A * B = B * A := by
  apply observable_ext ((observables d).mul_mem ha hb) ((observables d).mul_mem hb ha)
  apply ext_inner_left ℂ
  intro v
  refine DenseRange.induction_on (realize_dense d) v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
  have hc := observable_symmetry ((observables d).mul_mem (test_observable (adj x)) ha) hb
  rw [← operator_mul B,← mul_assoc,← mem_observables.mp hb] at hc
  rw [← multiplier_vacuum x,← show unitVec d = _ from rfl,multiplier_inner,multiplier_inner]
  exact hc

instance observables_commutative (d : ℕ) [NeZero d] : IsMulCommutative (observables d) :=
  IsMulCommutative.of_setLike_mul_comm (fun _ ha _ hb => observable_commute ha hb)

end Kpz.Fluctuation
