import Kpz.ModeExclusion.PulseExchange
import Kpz.Profile.ScatterMomentDirection
import Kpz.Profile.ScatterPoincare

/-!
# Scalar gap for a pair of rectangular representations

In the invariant subspace a centred operator has zero partial trace over
either register. Hence the one-register Casimir controls its whole norm.
This applies to registers of different heights and widths.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

def frontAxis (κ : Type) [Fintype κ] [DecidableEq κ] (R : RectangleModule ι d a s) :=
  flatten ((auxHom ι κ).mapMatrix R.centered)

def backAxis (ι : Type) [Fintype ι] [DecidableEq ι] (W : RectangleModule κ d b t) :=
  flatten ((siteHom ι κ).mapMatrix W.centered)

def joint (d : ℕ) (D : Mat ι) := auxHom ι (Fin d) D

/-- Spin invariance written on the two registers and one physical site. -/
def Invariant (R : RectangleModule ι d a s) (W : RectangleModule κ d b t)
    (D : Mat (ι × κ)) :=
  Commute (joint d D) (frontAxis κ R + backAxis ι W)

omit [Nonempty ι] [Nonempty κ] [NeZero d] in
lemma Invariant.entry (h : Invariant R W D) (i j : Fin d) :
    Commute D (auxHom ι κ (R.X i j) + siteHom ι κ (W.X i j)) := by
  have he := h.eq
  unfold frontAxis backAxis joint at he
  rw [← map_add] at he
  have hh := flatten_intertwines he i j
  change D * (auxHom ι κ (R.centered i j) + siteHom ι κ (W.centered i j)) =
    (auxHom ι κ (R.centered i j) + siteHom ι κ (W.centered i j)) * D at hh
  simp only [RectangleModule.centered, Matrix.sub_apply, Matrix.smul_apply, map_sub, map_smul,
    Matrix.one_apply, apply_ite, map_one, map_zero] at hh
  split_ifs at hh
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      sub_add_sub_comm, sub_left_inj] at hh
    rw [commute_iff_eq,Matrix.mul_add,Matrix.add_mul]
    exact hh
  · simpa [commute_iff_eq] using hh

omit [NeZero d] in
lemma Invariant.partial (h : Invariant R W D) : ptrA D = tauA D • 1 := by
  obtain ⟨c,hc⟩ := W.commutant (ptrA D) fun i j => partial_commute (siteHom ι κ)
    (fun A => tau_site_partial A D) (by rw [add_comm]; exact h.entry i j)
    (fun _ => aux_site_comm _ _)
  have ht := tau_site_partial 1 D
  rw [map_one,Matrix.one_mul,Matrix.one_mul,hc,tauA_smul,tauA_one,mul_one] at ht
  rw [hc,ht]

omit [Nonempty ι] [NeZero d] in
private lemma bracket_norm (A : Fin n → Mat ι) (D : Mat ι) (S : Kpz.LaxFamily.Setting n d)
    (c : ℂ) :
    normalizedHS (joint d D * Cut.Contact.spin A S.V.T c - Cut.Contact.spin A S.V.T c * joint d D)^2 =
      4 * (S.V.cT * ∑ i, normalizedHS (A i*D-D*A i)^2) := by
  rw [Cut.normalizedHS_sub_rev]
  have he :
      Cut.Contact.spin A S.V.T c * joint d D - joint d D * Cut.Contact.spin A S.V.T c =
      Cut.Contact.spin (fun i => A i * D) S.V.T 0 - Cut.Contact.spin (fun i => D * A i) S.V.T 0 := by
    simp only [Cut.Contact.spin, joint, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, add_sub_add_right_eq_sub,
      Finset.sum_mul, Finset.mul_sum, auxHom_apply, ← mul_kronecker_mul]
  rw [he,spin_difference]

lemma Invariant.poincare (h : Invariant R W D) (ht : tauA D = 0)
    (hS : IsDefiningSU S) (ha : a ≤ d) :
    2 * S.V.cT * normalizedHS D^2 ≤
      normalizedHS (joint d D * frontAxis κ R - frontAxis κ R * joint d D)^2 := by
  have he := normalized_poincare (R.aux S hS ha) hS D
  rw [h.partial, ht, zero_smul, map_zero, sub_zero] at he
  rw [frontAxis,spin_flatten R hS ha,bracket_norm]
  linarith only [mul_le_mul_of_nonneg_left he S.cV_pos.le]

omit [Nonempty ι] [Nonempty κ] [NeZero d] in
lemma front_radius (R : RectangleModule ι d a s) (ha : a ≤ d) (ha₁ : 1 ≤ a) :
    Radius (frontAxis κ R) (RectangleModule.halfWidth a s) := by
  have h := extend_quadratic (R.centered_quadratic ha) (auxHom ι κ) conjTranspose_auxHom
  unfold frontAxis
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < a := ha₁
    unfold RectangleModule.halfWidth
    positivity
  · rw [flatten_adjoint,twoPoint_adjoint h]
  · rw [← map_mul,h.square,map_smul,map_one]

omit [Nonempty ι] [Nonempty κ] [NeZero d] in
lemma back_radius (W : RectangleModule κ d b t) (hb : b ≤ d) (hb₁ : 1 ≤ b) :
    Radius (backAxis ι W) (RectangleModule.halfWidth b t) := by
  have h := extend_quadratic (W.centered_quadratic hb) (siteHom ι κ) conjTranspose_siteHom
  unfold backAxis
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < b := hb₁
    unfold RectangleModule.halfWidth
    positivity
  · rw [flatten_adjoint,twoPoint_adjoint h]
  · rw [← map_mul,h.square,map_smul,map_one]

set_option maxHeartbeats 600000 in
theorem rectangular_tangent (R : RectangleModule ι d a s) (W : RectangleModule κ d b t)
    (ha : a ≤ d) (hb : b ≤ d) (v : ℝ) :
    ∃ (E : unitaryGroup (ι × κ) ℂ) (D : Mat (ι × κ)), tauA D = 0 ∧
      Tangent (frontAxis κ R) (backAxis ι W) v (joint d E.val) (joint d D) := by
  unfold joint
  apply tangent_exists (X := frontAxis κ R) (Y := backAxis ι W) (v := v)
    (auxHom (ι × κ) (Fin d)) (fun A => (conjTranspose_auxHom A).symm)
  intro u
  obtain ⟨E, -, h⟩ := (R.evaluation ha).exists_exchange (W.evaluation hb) u v
  exact ⟨E,exchange_flatten (X := (auxHom ι κ).mapMatrix R.centered)
    (Y := (siteHom ι κ).mapMatrix W.centered) (u := u) (v := v) (U := E.val) h⟩

end Kpz.ModeExclusion.Quantum
