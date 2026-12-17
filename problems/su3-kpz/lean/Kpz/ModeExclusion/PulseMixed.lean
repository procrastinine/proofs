import Kpz.ModeExclusion.PulseCasimir
import Kpz.Profile.ScatterAdjacentTrace

/-!
# The leading part of the scalar cut

Write X and Y for the two spin operators meeting the same physical site,
and Z for the contraction of their auxiliary charges. Invariance of each
interaction gives [X,Y+Z]=[Y,X+Z]=0, which fixes the coefficient and sign
in the leading part of the differentiated exchange.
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

/-- The mixed Casimir, with one factor of two from the trace convention. -/
def mixed (S : Kpz.LaxFamily.Setting n d) (R : RectangleModule ι d a s)
    (W : RectangleModule κ d b t) :=
  (2:ℂ) • ∑ i, auxHom ι κ (R.action (S.V.T i)) * siteHom ι κ (W.action (S.V.T i))

lemma mixed_zero_trace (S : Kpz.LaxFamily.Setting n d) (R : RectangleModule ι d a s)
    (W : RectangleModule κ d b t) (ha : a ≤ d) :
    tauA (mixed S R W) = 0 := by
  rw [mixed, tauA_smul]
  have ht {β : Type} [Fintype β] (T : β → Mat (ι × κ)) :
      tauA (∑ i, T i) = ∑ i, tauA (T i) := by
    rw [tauA,trace_sum, Finset.mul_sum]
    rfl
  rw [ht, Finset.sum_eq_zero (fun i _ => mixed_zero (R.trace_action_zero ha
    (S.V.trace_T i)) _),mul_zero]

omit [Nonempty κ] in
lemma axis_generator (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (ha : a ≤ d) (F : Mat ι →ₐ[ℂ] Mat κ) (i : Fin n) :
    Commute (flatten (F.mapMatrix R.centered))
      (auxHom κ (Fin d) (F (R.action (S.V.T i))) + siteHom κ (Fin d) (S.V.T i)) := by
  let A := R.aux S hS ha
  have h := Zof_comm_of A 2 ((a:ℝ)*s/d-(s-(a:ℝ))/2) _ (Xof_comm_E A i)
  change _ * (auxHom ι (Fin d) (A.T i) + siteHom ι (Fin d) (S.V.T i)) =
      (auxHom ι (Fin d) (A.T i) + siteHom ι (Fin d) (S.V.T i)) * _ at h
  have hc := congrArg (Cut.extend (Fin d) F) h
  rw [show A = R.aux S hS ha by rfl, R.zof S hS ha, R.aux_T,
    map_mul,map_mul,map_add,Cut.extend_auxHom,Cut.extend_siteHom,Cut.extend_flatten] at hc
  exact hc

omit [Nonempty ι] in
lemma axis_other (R : RectangleModule ι d a s) (F : Mat ι →ₐ[ℂ] Mat κ)
    {B : Mat κ} (h : ∀ A, Commute (F A) B) :
    Commute (flatten (F.mapMatrix R.centered)) (auxHom κ (Fin d) B) := by
  have he : Intertwines B (F.mapMatrix R.centered) (F.mapMatrix R.centered) :=
    fun i j => (h (R.centered i j)).symm.eq
  exact he.flatten_eq.symm

private lemma commutes_sum (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (ha : a ≤ d) (F : Mat ι →ₐ[ℂ] Mat κ) (B : Fin n → Mat κ)
    (h : ∀ A i, Commute (F A) (B i)) (c : ℂ) :
    Commute (flatten (F.mapMatrix R.centered))
      (joint d ((2:ℂ) • ∑ i, F (R.action (S.V.T i))*B i) + Cut.Contact.spin B S.V.T c) := by
  rw [Cut.Contact.spin, joint, map_smul, map_sum, ← add_assoc, ← smul_add,
    ← Finset.sum_add_distrib]
  apply Commute.add_right _ ((Commute.one_right _).smul_right _)
  apply Commute.smul_right
  refine Commute.sum_right _ _ _ fun i _ => ?_
  have hc := axis_other R F (B := B i) (fun A => h A i)
  have ht : B i ⊗ₖ S.V.T i = siteHom κ (Fin d) (S.V.T i) * auxHom κ (Fin d) (B i) := by
    rw [siteHom_apply, auxHom_apply, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [map_mul, ht, ← Matrix.add_mul]
  exact (axis_generator hS R ha F i).mul_right hc

lemma mixed_front (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (W : RectangleModule κ d b t) (ha : a ≤ d) (hb : b ≤ d) :
    Commute (frontAxis κ R) (joint d (mixed S R W) + backAxis ι W) := by
  rw [backAxis, spin_flatten W hS hb]
  exact commutes_sum hS R ha (auxHom ι κ) (fun i => siteHom ι κ (W.action (S.V.T i)))
    (fun _ _ => aux_site_comm _ _) _

lemma mixed_back (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (W : RectangleModule κ d b t) (ha : a ≤ d) (hb : b ≤ d) :
    Commute (backAxis ι W) (joint d (mixed S R W) + frontAxis κ R) := by
  rw [frontAxis, spin_flatten R hS ha, mixed]
  simp_rw [aux_site_comm]
  exact commutes_sum hS W hb (siteHom ι κ) (fun i => auxHom ι κ (R.action (S.V.T i)))
    (fun _ _ => (aux_site_comm _ _).symm) _

lemma mixed_bracket (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (W : RectangleModule κ d b t) (ha : a ≤ d) (hb : b ≤ d) :
    joint d (mixed S R W) * frontAxis κ R - frontAxis κ R * joint d (mixed S R W) =
      frontAxis κ R * backAxis ι W - backAxis ι W * frontAxis κ R := by
  have h := (mixed_front hS R W ha hb).eq
  rw [Matrix.mul_add,Matrix.add_mul] at h
  rw [sub_eq_sub_iff_add_eq_add,← h,add_comm]

lemma mixed_invariant (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
    (W : RectangleModule κ d b t) (ha : a ≤ d) (hb : b ≤ d) : Invariant R W (mixed S R W) := by
  have h := (mixed_front hS R W ha hb).eq
  have g := (mixed_back hS R W ha hb).eq
  rw [Matrix.mul_add,Matrix.add_mul] at h g
  rw [Invariant,commute_iff_eq,Matrix.mul_add,Matrix.add_mul]
  exact add_right_cancel (b := _ + _) (show
    _ + (backAxis ι W * frontAxis κ R + frontAxis κ R * backAxis ι W) = _ by
      rw [add_add_add_comm, ←h, ←g]; abel)

lemma Invariant.norm_le (h : Invariant R W D) (ht : tauA D = 0)
    (hS : IsDefiningSU S) (ha : a ≤ d) :
    Real.sqrt (2*S.V.cT) * normalizedHS D ≤
      normalizedHS (joint d D * frontAxis κ R - frontAxis κ R * joint d D) := by
  apply le_of_sq_le_sq _ (normalizedHS_nonneg _)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) S.cV_pos.le)]
  exact h.poincare ht hS ha

open RectangleModule
variable {E : Mat (ι × κ)}

lemma Tangent.bound
    (h : Tangent (frontAxis κ R) (backAxis ι W) v (joint d E) (joint d D))
    (ht : tauA D = 0) (hS : IsDefiningSU S)
    (ha : a ≤ d) (ha₁ : 1 ≤ a) (hb : b ≤ d) (hb₁ : 1 ≤ b)
    (hw : 2*halfWidth b t ≤ halfWidth a s) :
    Real.sqrt (2*S.V.cT) * normalizedHS D ≤ 8*halfWidth b t/halfWidth a s := by
  have hx := front_radius (κ := κ) R ha ha₁
  exact (Invariant.norm_le (W := W) (R := R) h.total ht hS ha).trans
    ((h.driven hx).size hx (back_radius W hb hb₁) hw)

/-- The scalar cut of a thin row is the product of its spin cut with
the stationary plane of the large row, up to a second-order error. -/
theorem Tangent.mixed_bound
    (h : Tangent (frontAxis κ R) (backAxis ι W) v (joint d E) (joint d D))
    (ht : tauA D = 0) (hS : IsDefiningSU S)
    (ha : a ≤ d) (ha₁ : 1 ≤ a) (hb : b ≤ d) (hb₁ : 1 ≤ b)
    (hw : 2*halfWidth b t ≤ halfWidth a s) :
    Real.sqrt (2*S.V.cT) *
      normalizedHS (D - (((halfWidth a s ^ 2 + v^2:ℝ):ℂ))⁻¹ • mixed S R W) ≤
      20*halfWidth b t ^ 2 / halfWidth a s ^ 2 := by
  let z : ℂ := (((halfWidth a s ^ 2 + v^2:ℝ):ℂ))⁻¹
  have hc : Invariant R W (D - z • mixed S R W) := by
    unfold Invariant joint
    rw [map_sub,map_smul]
    exact h.total.sub_left (Commute.smul_left (mixed_invariant hS R W ha hb) _)
  have hz : tauA (D - z • mixed S R W) = 0 := by
    rw [tauA_sub,tauA_smul,mixed_zero_trace S R W ha,ht,mul_zero,sub_self]
  apply (hc.norm_le hz hS ha).trans
  have hx := front_radius (κ := κ) R ha ha₁
  rw [show joint d (D - z • mixed S R W) = joint d D - z • joint d (mixed S R W) by
      unfold joint; rw [map_sub,map_smul],
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, sub_sub_sub_comm,
    ← smul_sub, mixed_bracket hS R W ha hb, sub_eq_add_neg, ← smul_neg, neg_sub]
  exact (h.driven hx).expansion hx (back_radius W hb hb₁) hw

end Kpz.ModeExclusion.Quantum

