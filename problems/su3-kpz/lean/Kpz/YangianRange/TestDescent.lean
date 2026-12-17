import Kpz.YangianRange.BracketTrace
import Kpz.YangianRange.InteriorPair
import Kpz.YangianRange.RationalClassification

/-!
# Descent from the full symmetry algebra

Suppose an invariant interaction is nontrivial modulo its ends
and passes the ordered-pair test for two nested simple algebras.
The larger algebra supplies a rational bond. Its derivative then
passes the smaller test with a coefficient fixed by the two adjoint
Casimirs. This obtains the original gate without deciding whether
the two Lie images coincide.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Filter

variable {H : LieAlg n} {W : Rep H (Fin d)} {B : Obs d (m+1)}
    {A : One d} {h : Two d} {v : Fin N → ℝ} {w : Fin n → ℝ}

omit [NeZero d] in
lemma restrict_spin (hi : lieImage V ≤ lieImage W) (hb : SpinInvariant W B) :
    SpinInvariant V B := fun i => spin_image hb (hi (spin_mem V i))

omit [NeZero d] in
theorem InteriorCommutes.symm {F P : ∀ L, Obs d L} (hc : InteriorCommutes F P) :
    InteriorCommutes P F := by
  obtain ⟨k,hk⟩ := hc
  refine ⟨k,?_⟩
  filter_upwards [hk] with L hL i hi hi' X
  rw [ad_skew]
  exact (hL i hi hi' X).neg_left

theorem InteriorCommutes.oriented_pair (hc : InteriorCommutes (interval B) (interval (toCfg h)))
    (ha : SpinInvariant V B) (hh : Invariant V h) (ht : PairTest V (interval B) v) :
    InteriorCommutes (interval B) (interval (toCfg (adM h (oriented V (V.act v))))) := by
  have h₀ := ((hc.pair ha (spin_cfg.mpr hh) ht).symm.smul Complex.I).symm
  simpa only [Tensor.ordered_two,map_smul,← Tensor.cfg_ad,interval_smul,smul_smul,mul_neg,
    Complex.I_mul_I,neg_neg,one_smul] using h₀

namespace Tensor

lemma variation_interior (hi : lieImage V ≤ lieImage W) (he : W.act w = V.act v)
    (hb : SpinInvariant W B) (hh : Invariant W h)
    (hc : InteriorCommutes (interval B) (interval (toCfg h)))
    (ht : PairTest V (interval B) v) (hs : PairTest W (interval B) w) :
    InteriorCommutes (interval B) (interval (toCfg (adM h (residual V W (V.act v))))) := by
  have hv := hc.oriented_pair (restrict_spin hi hb)
    (spin_cfg.mp (restrict_spin hi (spin_cfg.mpr hh))) ht
  have hw := hc.oriented_pair hb hh hs
  rw [he] at hw
  rw [residual,map_sub,map_smul,map_smul,toCfg_sub,toCfg_smul,toCfg_smul]
  have h' := ((hv.symm.smul (H.Cadj:ℂ)).subtract hw.symm (G.Cadj:ℂ)).symm
  unfold InteriorCommutes at h' ⊢
  simp only [interval_sub,interval_smul]
  exact h'

/-- Both variations of the physical bond agree after dividing by the
adjoint Casimir. The conclusion is a two-site matrix equality. -/
theorem variation_zero (Q : RationalSquare W) (hi : lieImage V ≤ lieImage W)
    (he : W.act w = V.act v) (hv : V.act v ≠ 0)
    (hb : SpinInvariant W B) (hz : ntr B = 0) (hn : ¬ Ends (interval B))
    (ht : PairTest V (interval B) v) (hs : PairTest W (interval B) w) :
    adM Q.h8 (residual V W (V.act v)) = 0 := by
  have hw : W.act w ≠ 0 := he.symm ▸ hv
  have hw₀ : w ≠ 0 := fun h => hw (by rw [h,W.act_zero])
  have hc := Density.commutant_of_test Q hw (Represents.self hb) hw₀ hs
  have hx := variation_interior hi he hb Q.invariant hc ht hs
  have hu := Kpz.ThermalVertex.singleSpin_of_local (Q.test w) Q.invariant Q.herm hw₀ two_ne_zero
  obtain ⟨b,hr⟩ := slice_exists hu Q.invariant
  have hf : Yangian.flip Q.h8 = Q.h8 :=
    (flip_swap _).trans ((Q.test w).swap Q.invariant hw₀ two_ne_zero)
  exact (rigid_rational Q hw).variation hn (hc.center (spin_cfg.mpr Q.invariant))
    (residual_full hi hr hf (act_mem V v)) hx hb hz (Represents.self hb).ends
    (diagonal_variation hi (act_mem V v) Q.invariant)

theorem descend_test (Q : RationalSquare W) (hi : lieImage V ≤ lieImage W)
    (he : W.act w = V.act v) (hv : V.act v ≠ 0)
    (hb : SpinInvariant W B) (hz : ntr B = 0) (hn : ¬ Ends (interval B))
    (ht : PairTest V (interval B) v) (hs : PairTest W (interval B) w) :
    Test V Q.h8 (2 * G.Cadj / H.Cadj) (V.act v) := by
  have hu := variation_zero Q hi he hv hb hz hn ht hs
  have hw : adM Q.h8 (oriented W (V.act v)) = (2:ℂ) • contrast (V.act v) := by
    rw [← he]
    simpa only [Test,oriented_apply,contrast_apply,Complex.ofReal_ofNat] using Q.test w
  rw [residual,map_sub,map_smul,map_smul,hw,sub_eq_zero] at hu
  change adM Q.h8 (oriented V (V.act v)) = ((2 * G.Cadj / H.Cadj : ℝ):ℂ) • contrast (V.act v)
  apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr H.Cadj_pos.ne')
  dsimp only
  rw [hu,smul_smul,smul_smul]
  congr 1
  push_cast
  field_simp [H.Cadj_pos.ne']

end Tensor
end Kpz.Yangian.Range
