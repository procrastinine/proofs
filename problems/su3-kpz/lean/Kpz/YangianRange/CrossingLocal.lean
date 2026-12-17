import Kpz.YangianRange.CrossingScalar
import Kpz.YangianRange.BulkTest

/-!
# From a single bulk test to a local variation of a whole row

The result uses the physical tensor square and its consistent
ratio equations. At sufficiently large rapidities the ordered-pair
equation forces an exact endpoint identity for the product of the
physical gates, regardless of the range of the interaction.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

lemma cut_scalar (R : Two d) (c : ℂ) (X : register d m) :
    cut (c • R) X = c • cut R X := by
  rw [cut_apply,cut_apply,map_smul,map_smul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

lemma normalize (Q : RationalSquare V) (t : ℝ) (A : Obs d (m+1)) (X : register d m)
    {c : ℂ} (hc : c ≠ 0)
    (h : adM (phys A) (run (c • Q.R t) (m+1)) = cut (c • Q.R t) X) :
    adM (phys A) (full Q (m+1) t) = cut (Q.R t) ((c^m)⁻¹ • X) := by
  rw [run_smul,map_smul,pow_succ',← smul_smul,cut_scalar] at h
  rw [run_real] at h
  have hh := smul_right_injective _ hc h
  rw [map_smul,← hh,inv_smul_smul₀ (pow_ne_zero _ hc)]

omit [NeZero d] in
lemma metric_ne {v : Fin N → ℝ} (hv : V.act v ≠ 0) : V.cT ≠ 0 := by
  intro h
  have hz (a : Fin N) : V.T a = 0 := by
    apply eq_zero_of_re_ntr_conjTranspose_mul_self
    rw [V.herm,V.trace_orth a a,ite_eq_left rfl,Complex.ofReal_re,h]
  apply hv
  simp only [Rep.act,hz,smul_zero,Finset.sum_const_zero]

end Kpz.Yangian.Range.Crossing

namespace Kpz.Yangian.Range.Row

open Periodic Block Crossing

variable {N d m : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Obs d (m+1)} {v y : Fin N → ℝ} {F : ∀ L, Obs d L}

theorem local_variation_of_difference (Q : RationalSquare V) (hV : V.cT ≠ 0)
    (ha : SpinInvariant V A) (ht : ∀ a, Difference (adM A (ordered V (V.T a) (m+1)))) :
    LocalVariation Q A := by
  obtain ⟨g⟩ := germ Q
  obtain ⟨X,hx⟩ := g.approx ha
  have he := eventually_nhdsWithin_of_eventually_nhds (s:={0}ᶜ) (hx.vanish hV ha ht)
  filter_upwards [g.axis,real_axis.eventually he] with t h e
  obtain ⟨c,hc,hg⟩ := h
  rw [Germ.error,Germ.action,hg,sub_eq_zero] at e
  exact ⟨(c^m)⁻¹ • X (t:ℂ)⁻¹,Crossing.normalize Q t A _ hc e⟩

theorem local_variation (Q : RationalSquare V) (hv : V.act v ≠ 0) (ha : Represents V A F)
    (hy : y ≠ 0) (ht : PairTest V F y) : LocalVariation Q A := by
  obtain ⟨B,hB,he,_⟩ := ha.test_witness hy ht
  exact local_variation_of_difference Q (metric_ne hv) ha.spin fun a => ⟨B a,hB a,he a⟩

end Kpz.Yangian.Range.Row
