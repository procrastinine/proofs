import Kpz.YangianRange.LieField
import Kpz.YangianRange.Canonical
import Kpz.YangianRange.BoundaryRoot

/-!
# The one-site term must commute with the tested spin

A distant-pair measurement gives an equation on one density. Its
first term is the simultaneous change on the whole support, while
its second term uses just the first site. After projecting off the
field, the remaining change vanishes by orthogonality. In the
field equation the two terms combine by Jacobi.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {X Y : One d}

def Balance (V : Rep G (Fin d)) (A : Obs d (m+1)) (X : One d) : Prop :=
  ∀ b, (V.cT:ℂ) • adM A (sumSpin (adM (V.T b) X) (m+1)) +
    ∑ a, ntr (loc 0 (V.T b) * adM A (sumSpin (V.T a) (m+1))) •
      loc 0 (adM (V.T a) X) = 0

omit [NeZero d] in
lemma Balance.leg (h : Balance V A X) (hc : V.cT ≠ 0)
    (hx : X ∈ lieImage V) (b : Fin N) :
    ∃ Z ∈ lieImage V, adM A (sumSpin (adM (V.T b) X) (m+1)) = loc 0 Z := by
  let f (a : Fin N) := ntr (loc 0 (V.T b) * adM A (sumSpin (V.T a) (m+1)))
  let Z := ∑ a, f a • adM (V.T a) X
  have hz : Z ∈ lieImage V := (lieImage V).sum_mem fun a _ =>
    (lieImage V).smul_mem _ (lieImage_ad (spin_mem V a) hx)
  refine ⟨-(V.cT:ℂ)⁻¹ • Z,(lieImage V).smul_mem _ hz,?_⟩
  apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr hc)
  dsimp only
  rw [loc_smul,smul_smul,mul_neg,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc),
    neg_one_smul,eq_neg_iff_add_eq_zero]
  simp only [Z,loc_sum,loc_smul]
  exact h b

omit [NeZero d] in
lemma Balance.subtract (h : Balance V A X) (hc : V.cT ≠ 0)
    (hx : X ∈ lieImage V) (hh : Xᴴ = X) (hn : X ≠ 0)
    (hy : Y ∈ lieImage V) (ho : FieldOrthogonal V (A - loc 0 Y)) :
    SpinInvariant V (A - loc 0 Y) := by
  apply ho.invariant hx hh hn
  intro b
  obtain ⟨Z,hz,he⟩ := h.leg hc hx b
  refine ⟨Z - adM Y (adM (V.T b) X),(lieImage V).sub_mem hz
    (lieImage_ad hy (lieImage_ad (spin_mem V b) hx)),?_⟩
  rw [Coproduct.ad_sub,he,loc_rotate,loc_sub]

omit [NeZero d] in
lemma spin_resolution (hx : X ∈ lieImage V) :
    (∑ a, ntr (X * V.T a) • V.T a) = (V.cT:ℂ) • X := by
  obtain ⟨v,rfl⟩ := hx
  have h (a : Fin N) : ntr (V.lc v * V.T a) = (V.cT:ℂ) * v a := by
    rw [V.lc_apply,Finset.sum_mul,ntr_sum]
    simp only [smul_mul_assoc,ntr_smul,V.trace_orth,mul_ite,mul_zero,sum_ite_eq',
      mem_univ,ite_true,mul_comm]
  simp only [h,mul_smul,← Finset.smul_sum]
  rw [Rep.lc_apply]

omit [NeZero d] in
lemma spin_resolution_ad (hx : X ∈ lieImage V) (Y : One d) :
    (∑ a, ntr (X * V.T a) • adM (V.T a) Y) = (V.cT:ℂ) • adM X Y := by
  simp only [ad_skew _ Y,smul_neg,Finset.sum_neg_distrib,← map_smul,← map_sum,spin_resolution hx]



lemma Balance.field_commutes (h : Balance V A X) (hc : V.cT ≠ 0)
    (hx : X ∈ lieImage V) (hy : Y ∈ lieImage V) (hs : SpinInvariant V (A - loc 0 Y)) :
    Commute Y X := by
  have hact {Z : One d} (hz : Z ∈ lieImage V) :
      adM A (sumSpin Z (m+1)) = loc 0 (adM Y Z) := by
    have e : adM (A-loc 0 Y) (sumSpin Z (m+1)) = 0 := sub_eq_zero.mpr (spin_image hs hz)
    rwa [Coproduct.ad_sub,loc_rotate,sub_eq_zero] at e
  have hzero (b : Fin N) : adM (V.T b) (adM Y X) = 0 := by
    have ht (a : Fin N) : ntr (V.T b * adM Y (V.T a)) =
        -ntr (adM Y (V.T b) * V.T a) := by rw [ntr_ad, neg_neg]
    have hb := h b
    rw [hact (lieImage_ad (spin_mem V b) hx)] at hb
    simp only [hact (spin_mem V _),loc_mul_loc,ntr_loc,ht,neg_smul,Finset.sum_neg_distrib,
      ← loc_smul,← loc_sum,spin_resolution_ad (lieImage_ad hy (spin_mem V b))] at hb
    rw [← sub_eq_add_neg,←loc_sub,← smul_sub,ad_derivation Y,add_sub_cancel_left,loc_smul] at hb
    exact loc_inj (0 : Fin (m+1)) ((smul_eq_zero.mp hb).resolve_left
      (Complex.ofReal_ne_zero.mpr hc))
  have e := Tensor.casimir (lieImage_ad hy hx)
  simp only [hzero,map_zero,Finset.sum_const_zero] at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp e.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne'))

end Kpz.Yangian.Range
