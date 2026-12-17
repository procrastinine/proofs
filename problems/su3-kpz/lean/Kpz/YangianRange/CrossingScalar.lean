import Kpz.YangianRange.CrossingDerivative
import Kpz.YangianRange.Rotate

/-!
# Excluding an auxiliary scalar obstruction

The trace of the variation is an endpoint difference at every
nearby parameter. Its first surviving coefficient must therefore
be a difference of physical translates. For an auxiliary scalar
error the coefficient is a nonzero multiple of that scalar.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Germ

variable {Q : RationalSquare V} (g : Germ Q)

def opposite (z : ℂ) := g.W (move (shift G) z)

def fraction (z : ℂ) := ntr (channel (g.R z) (g.opposite z) 1)

omit [NeZero d] in
lemma regular_opposite : AnalyticAt ℂ g.opposite 0 :=
  g.analytic_W.comp_of_eq (regular_move _) (move_zero _)

omit [NeZero d] in
lemma opposite_zero : g.opposite 0 = 1 := by rw [opposite,move_zero,g.origin_W]

omit [NeZero d] in
lemma regular_fraction : AnalyticAt ℂ g.fraction 0 :=
  regular_ntr (regular_channel g.regular g.regular_opposite 1)

lemma fraction_zero : g.fraction 0 = 1 := by
  rw [fraction,g.origin,g.opposite_zero,channel_apply,sandwich,map_one,one_mul,one_mul]
  change ntr (trL (1 : Two d)) = _
  rw [ntr_trL,ntr_one]

lemma fraction_data : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ U,
    channel (g.R z) (g.opposite z) U = (ntr U * g.fraction z) • 1 := by
  filter_upwards [g.crossing] with z h U
  obtain ⟨c,hc⟩ := h
  have hh : g.fraction z = c := by
    rw [fraction,opposite,hc,ntr_one,one_mul,ntr_smul,ntr_one,mul_one]
  rw [hh]
  exact hc U

variable {g} {A : Obs d (m+1)} {X : ℂ → register d m}

lemma Approx.leading (hx : g.Approx A X) {H : ℂ → One d → Obs d (m+1)}
    (hf : ∀ U, AnalyticAt ℂ (fun z => H z U) 0) {n : ℕ}
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ U,
      changeTrace (run (g.R z) (m+1)) (back (g.opposite z) (m+1))
          (g.error A X z) (g.error A X (move (shift G) z)) U = z^n • H z U) :
    ∀ U, Difference (H 0 U) := by
  let h := shift G
  let B := fun z => changeTrace (run (g.R z) m) (back (g.opposite z) m) (X z) (X (move h z))
  have hb : RegularTests B :=
    regular_change (regular_run g.regular m) (regular_back g.regular_opposite m)
      hx.regular (hx.regular.comp_of_eq (regular_move h) (move_zero h))
  apply ends_order g.regular g.regular_opposite g.regular_fraction g.origin
    g.opposite_zero g.fraction_zero hf n hb.remove
  · filter_upwards [g.data,hx.good,(move_tendsto h).eventually hx.good,
      (move_tendsto h).eventually g.inverse_data] with z hr ht hs hw U
    exact change_center (run_sym hr.1 _) (back_sym hw.1 _) ht.1 hs.1 U
  · filter_upwards [he,g.fraction_data,(move_tendsto h).eventually
      (eventually_nhdsWithin_of_eventually_nhds g.unit)] with z e hc hu U
    rw [ends_remove hc,← e]
    exact (ends_error hu hc A (X z) (X (move h z)) U).symm

lemma Approx.scalar_difference (hx : g.Approx A X) {Y : ℂ → register d (m+1)}
    (hy : AnalyticAt ℂ Y 0) (hy₀ : Y 0 = phys (ptrA (Y 0))) {n : ℕ} (hn : n ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), g.error A X z = z^n • Y z) :
    Difference (ptrA (Y 0)) := by
  let h := shift G
  let M := fun z => run (g.R z) (m+1)
  let W := fun z => back (g.W z) (m+1)
  have hm : AnalyticAt ℂ M 0 := regular_run g.regular _
  have hw : AnalyticAt ℂ W 0 := regular_back g.analytic_W _
  have hm₀ : M 0 = 1 := by simp only [M,g.origin,run_one]
  have hw₀ : W 0 = 1 := by simp only [W,g.origin_W,back_one]
  have hu : ∀ᶠ z in 𝓝 (0:ℂ), M z * W z = 1 :=
    g.unit.mono fun _ hz => run_back hz.1 _
  let H := fun z U => dslope (fun t => shifted M W Y h n t U) 0 z
  have hf (U : One d) : AnalyticAt ℂ (fun z => H z U) 0 :=
    (shifted_regular hm hw hy h n U).dslope 0
  have hk : ∀ U, Difference (H 0 U) := by
    apply hx.leading hf (n:=n+1)
    filter_upwards [he,(move_tendsto h).eventually he] with z e e' U
    rw [e,e']
    change changeTrace (M z) (W (move h z)) _ _ U = _
    rw [shifted_factor,slope_remove (f:=fun t => shifted M W Y h n t U)
      (shifted_zero hm₀ hw₀ hy₀ h n U) z,pow_succ,smul_smul]
  have hs : H 0 1 = ((n:ℂ) * h) • ptrA (Y 0) := shifted_at_one hm hw hy hu hm₀ hw₀ h n
  have hn' : (n:ℂ) * h ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) (shift_ne G)
  have hh := (hk 1).smul ((n:ℂ) * h)⁻¹
  rwa [hs,inv_smul_smul₀ hn'] at hh


theorem Approx.vanish (hx : g.Approx A X) (hv : V.cT ≠ 0) (ha : SpinInvariant V A)
    (ht : ∀ a, Difference (adM A (ordered V (V.T a) (m+1)))) :
    ∀ᶠ z in 𝓝 (0:ℂ), g.error A X z = 0 := by
  by_contra hh
  obtain ⟨n,Y,hy,hy₀,he⟩ := hx.regular_error.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hh
  have hn : n ≠ 0 := by
    intro e
    have h := he.self_of_nhds
    rw [e,pow_zero,one_smul,hx.zero_error] at h
    exact hy₀ h.symm
  have h : ∀ᶠ z in 𝓝[≠] (0:ℂ), g.error A X z = z^n • Y z := by
    simpa only [sub_zero] using eventually_nhdsWithin_of_eventually_nhds (s:={0}ᶜ) he
  have hc := hx.central hv ha ht hy h
  obtain ⟨B,_,hb⟩ := hx.scalar_difference hy hc hn h
  apply hy₀
  refine orthogonal (hx.orth hy h) (X:=phys B) ?_
  rw [hc,hb,cut_one,phys,pad_site,pad_site,coboundary_apply,phys,map_sub]

end Germ

end Kpz.Yangian.Range.Crossing
