import Kpz.YangianRange.OrderedVariance
import Kpz.YangianRange.FreeLocal

/-!
# Exact growth in every direction once one spin passes

After subtracting the uniform field, all ordered commutators
are separate fixed end terms. On restoring the field one adds
the ordered spin of its bracket with the tested direction.
The end contribution and the cross term are eventually constant,
so the complete size dependence comes from the ordered spin.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {F E D : ∀ L, Obs d L} {v w : Fin N → ℝ}

lemma Ends.overlap_free (he : Ends E) (hd : Free D) :
    ∃ z : ℂ, ∀ᶠ L in atTop, ntr ((E L)ᴴ * D L) = z := by
  obtain ⟨k,U,W,h⟩ := he
  refine ⟨ntr (Uᴴ * D k) + ntr (Wᴴ * D k),?_⟩
  filter_upwards [h,eventually_ge_atTop k] with L hL hl
  rw [hL,conjTranspose_add,← Kpz.Experiment.pad_adjoint,← Kpz.Experiment.pad_adjoint,
    Matrix.add_mul,ntr_add,hd (by omega),hd (by omega)]

lemma Ends.ms_free (he : Ends E) (hd : Free D) :
    ∃ b : ℝ, ∀ᶠ L in atTop, ms (E L + D L) = b + ms (D L) := by
  obtain ⟨a,ha⟩ := he.eventually_fixed
  obtain ⟨z,hz⟩ := he.overlap_free hd
  refine ⟨a + 2*z.re,?_⟩
  filter_upwards [ha,hz] with L hl hz'
  rw [ms_add,hl,hz']; ring

theorem PairTest.quadratic (ht : PairTest V F v) (hv : V.act v ≠ 0)
    (he : Ends (fun L => F L - interval A L)) (hh : Aᴴ = A) (hz : ntr A = 0)
    (hw : ∀ᶠ L in atTop, SpinInvariant V (F L - sumSpin (V.act w) L)) (y : Fin N → ℝ) :
    ∃ b : ℝ, ∀ᶠ L in atTop, ms (adM (F L) (ordered V (V.act y) L)) =
      b + (L:ℝ) * (L-1:ℝ) / 2 * (V.cT * G.Cadj * ms (adM (V.act w) (V.act y))) := by
  obtain ⟨u,B,_,_,_,_,hr,hs⟩ := ht.remove_field hv he hh hz
  have ew := unique_field hv hw hr.invariant
  subst u
  have hv' : v ≠ 0 := fun h => hv (h.symm ▸ V.act_zero)
  have hend := (hr.test_ends y).mp (hr.test_all hv' hs y)
  obtain ⟨b,hb⟩ := hend.ms_free (Free.ordered V (adM (V.act w) (V.act y)))
  refine ⟨b,?_⟩
  filter_upwards [hb] with L hL
  have e : adM (sumSpin (V.act w) L) (ordered V (V.act y) L) =
      ordered V (adM (V.act w) (V.act y)) L := Coproduct.covariance (act_mem V w) _ _
  rwa [Coproduct.ad_sub,e,sub_add_cancel,
    ordered_ms (lieImage_ad (act_mem V w) (act_mem V y))] at hL

theorem FreeInteraction.quadratic (ha : FreeInteraction A F) (hv : V.act v ≠ 0)
    (ht : PairTest V F v) (y : Fin N → ℝ) :
    ∃ b : ℝ, ∀ᶠ L in atTop, ms (adM (F L) (ordered V (V.act y) L)) =
      b + (L:ℝ) * (L-1:ℝ) / 2 *
        (V.cT * G.Cadj * ms (adM (V.act (oneField V F)) (V.act y))) :=
  ht.quadratic hv ha.ends ha.herm ha.canonical.trace (ha.split hv ht).2.1.invariant y

end Kpz.Yangian.Range
