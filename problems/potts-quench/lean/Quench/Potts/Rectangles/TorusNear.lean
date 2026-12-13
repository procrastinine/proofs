module

public import Quench.Potts.Rectangles.TiltAll

/-!
# Comparison of oblique partition sums on rings of asymptotically equal lengths

A common perpendicular circumference can be chosen for both rectangles.
Their exchanged traces are then identical, so the original traces have
the same limit whenever one of them converges.
-/

@[expose] public section
noncomputable section

open Filter Topology Real
namespace Quench.Potts

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {l A w : ℝ}
  {P : Bulk l} {ι : Type*} {f : Filter ι} {N M : ι → ℕ}

theorem common_aspect (hn : Tendsto N f atTop) (ha : 0 < A) :
    ∃ K : ι → ℕ, Tendsto K f atTop ∧ Tendsto (fun i => (K i:ℝ)/N i) f (𝓝 A) := by
  refine ⟨fun i => ⌊A*(N i:ℝ)⌋₊,(tendsto_nat_floor_mul_atTop _ ha).comp hn,?_⟩
  exact (tendsto_nat_floor_mul_div_atTop ha.le).comp (tendsto_natCast_atTop_atTop.comp hn)

theorem ratio_next (hn : Tendsto N f atTop) (d : ℕ) :
    Tendsto (fun i => ((N i+d:ℕ):ℝ)/N i) f (𝓝 1) := by
  have hz : Tendsto (fun i => (d:ℝ)/N i) f (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have ht := hz.const_add 1
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  rw [Nat.cast_add,add_div,div_self (by positivity)]

theorem TorusBound.oblique_near (H : TorusBound C P) (D : Calibrated C P)
    (S : ∀ i, RowSpectrum C (N i)) (T : ∀ i, RowSpectrum C (M i))
    (hn : Tendsto N f atTop) (hm : Tendsto M f atTop)
    (hr : Tendsto (fun i => (M i:ℝ)/N i) f (𝓝 1))
    (ha : 0 < A) (hw : |w| ≤ H.height) (hw' : |sinh (π*w)| ≤ 1/4) :
    Tendsto (fun i => (S i).oblique P A w - (T i).oblique P A w) f (𝓝 0) := by
  obtain ⟨K,hk,hkr⟩ := common_aspect hn ha
  let U := fun i => Classical.choice (row_spectrum C (K i))
  have hkr' : Tendsto (fun i => (K i:ℝ)/M i) f (𝓝 A) := by
    have ht := hkr.div hr one_ne_zero
    rw [div_one] at ht
    refine ht.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [Pi.div_apply,div_div_div_cancel_right₀ (by positivity)]
  have hs := (H.exchange_all D S U hn hk ha hkr hw hw').sub
    (H.exchange_all D T U hm hk ha hkr' hw hw')
  simpa only [sub_sub_sub_cancel_right,sub_zero] using hs

end Quench.Potts
end
