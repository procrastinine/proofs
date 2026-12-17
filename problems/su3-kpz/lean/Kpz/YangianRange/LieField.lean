import Kpz.YangianRange.OrbitGeneration

/-!
# Orthogonal projection of a field at the first site

In a density centered at the first site, remove the component in
the span of the Lie matrices there. The orthogonal complement is
stable under simultaneous commutation. If variation along the
tangent space of a single orbit has only this one-site support,
the remaining density is invariant.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {X Y : One d}

def FieldOrthogonal (V : Rep G (Fin d)) (A : Obs d (m+1)) :=
  ∀ X ∈ lieImage V, ntr (loc 0 X * A) = 0

omit [NeZero d] in
lemma FieldOrthogonal.of_basis
    (h : ∀ b, ntr (loc 0 (V.T b) * A) = 0) : FieldOrthogonal V A := by
  rintro X ⟨w,rfl⟩
  simp only [Rep.lc_apply,loc_sum,loc_smul,Finset.sum_mul,ntr_sum,smul_mul_assoc,ntr_smul,h,
    mul_zero,Finset.sum_const_zero]

omit [NeZero d] in
lemma FieldOrthogonal.rotate (ha : FieldOrthogonal V A) (hx : X ∈ lieImage V) :
    FieldOrthogonal V (adM A (sumSpin X (m+1))) := by
  intro Y hy
  rw [ad_skew,mul_neg,← ntrL_apply,map_neg,ntrL_apply,← ntr_ad,sumSpin,total_ad,
    ha _ (lieImage_ad hx hy)]

omit [NeZero d] in
lemma loc_rotate (i : Fin L) (X Y : One d) :
    adM (loc i X) (sumSpin Y L) = loc i (adM X Y) := by
  rw [ad_skew,sumSpin,total_ad,ad_skew Y,loc_neg,neg_neg]

lemma real_field (hh : Aᴴ = A) (hV : V.cT ≠ 0) :
    ∃ v : Fin N → ℝ, FieldOrthogonal V (A - loc 0 (V.act v)) := by
  let r (a : Fin N) := ntr (loc 0 (V.T a) * A)
  let v := fun a => (r a).re / V.cT
  have hr (a : Fin N) : ((r a).re:ℂ) = r a := by
    apply Complex.conj_eq_iff_re.mp
    change star (ntr _) = _
    rw [← ntr_conjTranspose,conjTranspose_mul,hh,conjTranspose_loc,V.herm,ntr_mul_comm]
  refine ⟨v,FieldOrthogonal.of_basis ?_⟩
  intro b
  have hv : (v b:ℂ) * V.cT = r b := by
    rw [show v b = _ from rfl,Complex.ofReal_div,hr,div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr hV)]
  rw [Matrix.mul_sub,ntr_sub,loc_mul_loc,ntr_loc,V.ntr_T_mul_act,hv]
  exact sub_self _

omit [NeZero d] in
lemma FieldOrthogonal.disjoint (ha : FieldOrthogonal V A)
    (hx : X ∈ lieImage V) (he : A = loc 0 X) : A = 0 := by
  apply eq_zero_of_re_ntr_conjTranspose_mul_self
  have he' : Aᴴ = loc 0 Xᴴ := by rw [he,conjTranspose_loc]
  rw [he',ha _ (lieImage_star hx)]
  rfl

omit [NeZero d] in
lemma FieldOrthogonal.invariant (ha : FieldOrthogonal V A)
    (hx : X ∈ lieImage V) (hh : Xᴴ = X) (hn : X ≠ 0)
    (ht : ∀ a, ∃ Y ∈ lieImage V, adM A (sumSpin (adM (V.T a) X) (m+1)) = loc 0 Y) :
    SpinInvariant V A := by
  apply invariant_by_basis hx hh hn
  intro a
  obtain ⟨Y,hy,e⟩ := ht a
  exact sub_eq_zero.mp ((ha.rotate (lieImage_ad (spin_mem V a) hx)).disjoint hy e)

end Kpz.Yangian.Range
