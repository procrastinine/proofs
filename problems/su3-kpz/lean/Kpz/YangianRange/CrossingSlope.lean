import Kpz.YangianRange.CrossingSpin

/-!
# The first-order coupling detects the auxiliary commutant

At infinite rapidity the first variation of the normalized gate is
i times the split Casimir plus a scalar. Pairing one site with a
spin generator removes the scalar and recovers that generator with
the trace normalization of the representation.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

lemma step_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) : f z = f 0 + z • dslope f 0 z := by
  by_cases h : z = 0
  · rw [h,zero_smul,add_zero]
  rw [dslope_of_ne _ h,slope_def_module]
  simp only [sub_zero]
  rw [smul_inv_smul₀ h]
  abel

omit [NeZero d] in
lemma first_twist (V : Rep G (Fin d)) (a : Fin N) :
    tilt V V.T a + tilt V V.T a =
      adM (auxHom (Fin d) _ (V.T a)) (Complex.I • coupling V) := by
  have h := (coupling_invariant V).difference (Pi.single a 1)
  rw [V.act_single] at h
  change twist G (siteL V) (siteR V) a + twist G (siteL V) (siteR V) a = _
  rw [← twist_pair,← two_smul ℂ,smul_smul,map_smul,ad_skew _ (coupling V),smul_neg,
    ← neg_smul]
  change _ • adM (coupling V) (V.T a ⊗ₖ 1 - 1 ⊗ₖ V.T a) = _
  rw [h,smul_smul]
  congr 1
  ring

namespace Germ

variable {Q : RationalSquare V} (g : Germ Q)

omit [NeZero d] in
lemma slope_inv : Invariant V (dslope g.R 0 0) := by
  intro a
  let T := total (V.T a)
  let s := dslope g.R 0
  have hs : ContinuousAt s 0 := (g.regular.dslope 0).continuousAt
  refine limit_eq (hs.mul (continuousAt_const (y := T))) (continuousAt_const.mul hs) ?_
  filter_upwards [g.data,self_mem_nhdsWithin] with z h hz
  change dslope g.R 0 z * T = T * dslope g.R 0 z
  rw [dslope_of_ne _ (show z ≠ 0 from hz),slope_def_module,g.origin]
  exact (((h.1 a).sub_left (Commute.one_left T)).smul_left _).eq

omit [NeZero d] in
lemma slope_aux (a : Fin N) :
    adM (auxHom (Fin d) _ (V.T a)) (dslope g.R 0 0) =
      tilt V V.T a + tilt V V.T a := by
  let D := auxHom (Fin d) (Fin d) (V.T a)
  let H := tilt V V.T a
  have h := g.regular.continuousAt
  have hs := (g.regular.dslope 0).continuousAt
  have ht : adM D (dslope g.R 0 0) = g.R 0 * H + H * g.R 0 := by
    refine limit_eq ((adM D).continuous_of_finiteDimensional.continuousAt.comp hs)
      ((h.mul continuousAt_const).add (continuousAt_const.mul h)) ?_
    filter_upwards [g.data,self_mem_nhdsWithin] with z hz hn
    change adM D (dslope g.R 0 z) = g.R z * H + H * g.R z
    rw [dslope_of_ne _ (show z ≠ 0 from hn),slope_def_module,g.origin,
      map_smul,map_sub,ad_eq_zero (Commute.one_right D).eq,sub_zero,sub_zero]
    exact hz.2 a
  rw [g.origin,Matrix.one_mul,Matrix.mul_one] at ht
  exact ht

omit [NeZero d] in
theorem leading_gate : ∃ c : ℂ,
    dslope g.R 0 0 = Complex.I • coupling V + c • 1 := by
  have h : Invariant V (dslope g.R 0 0 - Complex.I • coupling V) :=
    g.slope_inv.sub (fun a => by
      rw [smul_mul_assoc,mul_smul_comm,coupling_invariant V a])
  obtain ⟨c,hc⟩ := h.scalar_of_left (fun a => by
    rw [ad_skew,map_sub]
    change -(adM (auxHom (Fin d) _ (V.T a)) _ - _) = 0
    rw [g.slope_aux,first_twist]
    exact neg_eq_zero.mpr (sub_eq_zero.mpr rfl))
  exact ⟨c,(sub_eq_iff_eq_add'.mp hc)⟩

end Germ

omit [NeZero d] in
lemma couple_id (V : Rep G (Fin d)) (a : Fin N) : couple (V.T a) 1 = 0 := by
  rw [couple,Matrix.mul_one,siteHom_apply,trR_kron,V.ntr_T,zero_smul]

omit [NeZero d] in
lemma couple_linear (V : Rep G (Fin d)) (a : Fin N) :
    couple (V.T a) (coupling V) = (V.cT:ℂ) • V.T a := by
  simp only [couple,coupling,siteHom_apply,Finset.mul_sum,trR_sum,← mul_kronecker_mul,
    Matrix.one_mul,trR_kron,V.trace_orth,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

omit [NeZero d] in
theorem Germ.leading_couple {Q : RationalSquare V} (g : Germ Q) (a : Fin N) :
    couple (V.T a) (dslope g.R 0 0) = (Complex.I * V.cT : ℂ) • V.T a := by
  obtain ⟨c,hc⟩ := g.leading_gate
  rw [hc,couple,Matrix.mul_add,mul_smul_comm,mul_smul_comm,trR_add,trR_smul,trR_smul]
  rw [← couple,← couple,couple_id,couple_linear,smul_zero,add_zero,smul_smul]

end Kpz.Yangian.Range.Crossing
