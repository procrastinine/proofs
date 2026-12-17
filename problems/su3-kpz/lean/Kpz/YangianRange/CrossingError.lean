import Kpz.YangianRange.CrossingLeading
import Kpz.Yangian.MixedSlices

/-!
# The auxiliary scalar error

Choose the insertion by trace projection. If the resulting error
has a first nonzero coefficient, that coefficient is scalar on the
auxiliary space. Its physical factor is perpendicular to every
difference of translates.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

lemma scalar_aux {M : register d m} (h : ∀ a, adM (source V m a) M = 0) :
    M = phys (ptrA M) := by
  apply Mixed.ext_entry
  intro i j
  obtain ⟨c,hc⟩ := V.irred (Mixed.entry i j M) fun a => by
    rw [← sub_eq_zero,← ad_apply,← Mixed.entry_ad_aux,ad_skew]
    change -Mixed.entry i j (adM (source V m a) M) = 0
    rw [h,map_zero,neg_zero]
  have he : ptrA M i j = ntr (Mixed.entry i j M) := rfl
  rw [phys,Mixed.entry_site,he,hc,ntr_smul,ntr_one,mul_one]

namespace Germ

variable {Q : RationalSquare V} (g : Germ Q)

def action (A : Obs d m) (z : ℂ) := adM (phys A) (run (g.R z) m)

omit [NeZero d] in
lemma action_sym {A : Obs d m} (ha : SpinInvariant V A) {z : ℂ} (hr : Conserves V (g.R z)) :
    Symmetric V (g.action A z) := by
  intro a
  exact ((Symmetric.phys ha a).mul_right (run_sym hr m a)).sub_right
    ((run_sym hr m a).mul_right (Symmetric.phys ha a))

lemma action_regular (A : Obs d m) : AnalyticAt ℂ (g.action A) 0 :=
  regular_ad (ι:=Fin d × Cfg d m) analyticAt_const (regular_run g.regular m)

def error (A : Obs d (m+1)) (X : ℂ → register d m) (z : ℂ) :=
  g.action A z - cut (g.R z) (X z)

structure Approx (A : Obs d (m+1)) (X : ℂ → register d m) : Prop where
  regular : AnalyticAt ℂ X 0
  good : ∀ᶠ z in 𝓝[≠] (0:ℂ), Symmetric V (X z) ∧ trR (X z) = 0 ∧
    lift d m (g.error A X z) = 0

variable {g} {A : Obs d (m+1)} {X : ℂ → register d m}

theorem approx (g : Germ Q) (ha : SpinInvariant V A) : ∃ X, g.Approx A X := by
  obtain ⟨X,hx,h⟩ := g.solve (g.action_regular A)
    (g.data.mono fun z hz => g.action_sym ha hz.1)
  exact ⟨X,hx,h⟩

lemma Approx.regular_error (hx : g.Approx A X) : AnalyticAt ℂ (g.error A X) 0 :=
  (g.action_regular A).fun_sub (regular_cut g.regular hx.regular)

lemma Approx.origin (hx : g.Approx A X) : X 0 = 0 := by
  have hh : lift d m (g.error A X 0) = 0 :=
    limit_eq (regular_linear (lift d m) hx.regular_error).continuousAt continuousAt_const
      (hx.good.mono fun _ h => h.2.2)
  have ht : trR (X 0) = 0 :=
    limit_eq (regular_linear (E:=register d m) (F:=One d) trRL hx.regular).continuousAt
      continuousAt_const (hx.good.mono fun _ h => h.2.1)
  rw [error,action,g.origin,run_one,ad_eq_zero (Commute.one_right _).eq,map_sub,map_zero,
    lift_cut,ht,map_zero,sub_zero,zero_sub,neg_eq_zero] at hh
  exact hh

lemma Approx.zero_error (hx : g.Approx A X) : g.error A X 0 = 0 := by
  rw [error,action,g.origin,run_one,ad_eq_zero (Commute.one_right _).eq,hx.origin,
    map_zero,sub_zero]

lemma Approx.orth {Y : ℂ → register d (m+1)} (hx : g.Approx A X) (hy : AnalyticAt ℂ Y 0)
    {n : ℕ} (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), g.error A X z = z^n • Y z) :
    lift d m (Y 0) = 0 := by
  refine limit_eq (regular_linear (lift d m) hy).continuousAt continuousAt_const ?_
  filter_upwards [hx.good,he,self_mem_nhdsWithin] with z h h' hz
  have hh := h.2.2
  rw [h',map_smul] at hh
  exact (smul_eq_zero_iff_right (pow_ne_zero n (show z ≠ 0 from hz))).mp hh

lemma Approx.no_spin {Y : ℂ → register d (m+1)} (hx : g.Approx A X)
    (ha : SpinInvariant V A) (hy : AnalyticAt ℂ Y 0)
    {n : ℕ} (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), g.error A X z = z^n • Y z) (a : Fin N) :
    spinProbe (V.T a) (Y 0) = 0 := by
  refine limit_eq (regular_linear (spinProbe (V.T a)) hy).continuousAt continuousAt_const ?_
  filter_upwards [hx.good,g.data,he,self_mem_nhdsWithin] with z h d h' hz
  have hh := congrArg (spinProbe (V.T a)) h'.symm
  rw [error,action,map_smul,map_sub,probe_commutes (ha a),spin_cut d.1,h.2.1,ad_apply,
    Matrix.zero_mul,Matrix.mul_zero,sub_zero,sub_zero] at hh
  exact (smul_eq_zero_iff_right (pow_ne_zero n (show z ≠ 0 from hz))).mp hh

lemma Approx.central {Y : ℂ → register d (m+1)} (hx : g.Approx A X) (hv : V.cT ≠ 0)
    (ha : SpinInvariant V A)
    (ht : ∀ a, Difference (adM A (ordered V (V.T a) (m+1))))
    (hy : AnalyticAt ℂ Y 0) {n : ℕ}
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), g.error A X z = z^n • Y z) :
    Y 0 = phys (ptrA (Y 0)) := by
  apply scalar_aux (V:=V)
  intro a
  obtain ⟨B,_,hb⟩ := ht a
  let W := fun z => (-(z/2)) • g.action B z - variation V z a (X z)
  have hw : AnalyticAt ℂ W 0 :=
    ((show AnalyticAt ℂ (fun z : ℂ => -(z/2)) 0 by fun_prop).fun_smul
      (g.action_regular B)).fun_sub (var_regular V _ hx.regular)
  have ht : ∀ᶠ z in 𝓝[≠] (0:ℂ), cut (g.R z) (W z) =
      z^n • variation V z a (Y z) := by
    filter_upwards [he,hx.good,g.data,self_mem_nhdsWithin] with z hz h t hn
    have h₁ := congrArg (variation V z a) hz
    rw [error,action,variation_sub,variation_density (show z ≠ 0 from hn) t.1 t.2 ha a hb,
      variation_cut (show z ≠ 0 from hn) t.1 t.2 h.1,var_smul] at h₁
    unfold W
    rw [map_sub]
    exact h₁
  have hh (b : Fin N) : spinProbe (V.T b) (variation V 0 a (Y 0)) = 0 := by
    rw [variation,defect,zero_smul,add_zero,probe_source,hx.no_spin ha hy he b,map_zero]
  obtain ⟨Z,hz⟩ := g.lift_order hv (var_regular V a hy) hh n hw ht
  rw [variation,defect,zero_smul,add_zero] at hz
  apply orthogonal _ hz
  rw [source,aux_lift,hx.orth hy he,map_zero]

end Germ
end Kpz.Yangian.Range.Crossing
