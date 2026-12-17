import Kpz.YangianRange.CrossingInsert

/-!
# Analytic families of auxiliary tests

Each matrix entry is considered as a function of complex inverse
rapidity. Taking a divided difference at zero preserves both the
linearity of a test and its analyticity.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def RegularTests (C : ℂ → Tests d m) : Prop :=
  ∀ U, AnalyticAt ℂ (fun z => C z U) 0

variable {C : ℂ → Tests d m}

omit [NeZero d] in
lemma regular_channel {ι : Type} [Fintype ι] [DecidableEq ι] {M W : ℂ → PairM (Fin d) ι}
    (hm : AnalyticAt ℂ M 0) (hw : AnalyticAt ℂ W 0) (U : One d) :
    AnalyticAt ℂ (fun z => channel (M z) (W z) U) 0 :=
  regular_linear (E:=PairM (Fin d) ι) (F:=Mat ι) ptrAL
    ((hm.fun_mul analyticAt_const).fun_mul hw)

omit [NeZero d] in
lemma regular_ntr {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℂ → Mat ι}
    (hm : AnalyticAt ℂ M 0) : AnalyticAt ℂ (fun z => ntr (M z)) 0 :=
  regular_linear (E:=Mat ι) (F:=ℂ) (ntrL ι) hm

omit [NeZero d] in
lemma regular_change {M W X Y : ℂ → register d m}
    (hm : AnalyticAt ℂ M 0) (hw : AnalyticAt ℂ W 0)
    (hx : AnalyticAt ℂ X 0) (hy : AnalyticAt ℂ Y 0) :
    RegularTests (fun z => changeTrace (M z) (W z) (X z) (Y z)) :=
  fun U => (regular_channel hx hw U).fun_sub
    (regular_channel hm ((hw.fun_mul hy).fun_mul hw) U)

omit [NeZero d] in
lemma RegularTests.remove (hc : RegularTests C) : RegularTests (fun z => removeMean (C z)) :=
  fun U => (hc U).fun_sub ((regular_ntr (hc 1)).fun_smul analyticAt_const)

lemma RegularTests.route {R W : ℂ → Two d} (hc : RegularTests C)
    (hr : AnalyticAt ℂ R 0) (hw : AnalyticAt ℂ W 0) (U : One d) :
    AnalyticAt ℂ (fun z => Crossing.route (R z) (W z) U (C z)) 0 := by
  simp only [route_apply]
  refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ => ?_
  exact (regular_linear (E:=One d) (F:=Obs d (m+1)) (locL 0)
      (regular_linear (E:=Two d) (F:=One d) (block a b)
        ((hr.fun_mul analyticAt_const).fun_mul hw))).fun_mul
    (regular_linear (E:=Obs d m) (F:=Obs d (m+1)) (padL d 0 (m+1) 1 m) (hc _))

lemma RegularTests.ends {R W : ℂ → Two d} {c : ℂ → ℂ} (hc : RegularTests C)
    (hr : AnalyticAt ℂ R 0) (hw : AnalyticAt ℂ W 0) (hs : AnalyticAt ℂ c 0) (U : One d) :
    AnalyticAt ℂ (fun z => Crossing.ends (R z) (W z) (c z) U (C z)) 0 :=
  (hs.fun_smul (regular_linear (E:=Obs d m) (F:=Obs d (m+1))
    (padL d 0 (m+1) 0 m) (hc U))).fun_sub (hc.route hr hw U)

private lemma extend_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℂ → E} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : ∀ z : ℂ, z ≠ 0 → f z = g z) (z : ℂ) : f z = g z := by
  by_cases hz : z = 0
  · subst z
    exact limit_eq hf hg (eventually_mem_nhdsWithin.mono he)
  exact he _ hz

omit [NeZero d] in
lemma RegularTests.divide (hc : RegularTests C) (hz : C 0 = 0) :
    ∃ D, RegularTests D ∧ ∀ z, C z = z • D z := by
  let B (U : One d) := dslope (fun z => C z U) 0
  have hb (U : One d) : AnalyticAt ℂ (B U) 0 := (hc U).dslope 0
  have he (U : One d) (z : ℂ) : C z U = z • B U z :=
    slope_remove (f:=fun t => C t U) (by rw [hz];rfl) z
  let D (z : ℂ) : Tests d m :=
    { toFun := fun U => B U z
      map_add' := fun U Y => by
        apply extend_eq (hb (U+Y)).continuousAt ((hb U).fun_add (hb Y)).continuousAt _ z
        intro t ht
        exact smul_right_injective _ ht (by
          dsimp only
          rw [smul_add,← he,← he,← he,map_add])
      map_smul' := fun c U => by
        apply extend_eq (hb (c • U)).continuousAt
          (analyticAt_const.fun_smul (hb U)).continuousAt _ z
        intro t ht
        exact smul_right_injective _ ht (by
          dsimp only
          rw [smul_comm t,← he,← he,map_smul,RingHom.id_apply]) }
  exact ⟨D,hb,fun z => LinearMap.ext fun U => he U z⟩


variable {R W : ℂ → Two d} {c : ℂ → ℂ} {H : ℂ → One d → Obs d (m+1)}

theorem ends_order (hr : AnalyticAt ℂ R 0) (hw : AnalyticAt ℂ W 0)
    (hs : AnalyticAt ℂ c 0) (hr₀ : R 0 = 1) (hw₀ : W 0 = 1) (hs₀ : c 0 = 1)
    (hf : ∀ U, AnalyticAt ℂ (fun z => H z U) 0)
    (n : ℕ) (hc : RegularTests C)
    (ht : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ U, ntr (C z U) = 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ U, ends (R z) (W z) (c z) U (C z) = z^n • H z U) :
    ∀ U, Difference (H 0 U) := by
  induction n generalizing C
  all_goals
    have h₀ (U : One d) : ntr (C 0 U) = 0 :=
      limit_eq (regular_ntr (hc U)).continuousAt continuousAt_const (ht.mono fun _ h => h U)
  case zero =>
    intro U
    have e := limit_eq (hc.ends hr hw hs U).continuousAt (hf U).continuousAt
      (he.mono fun _ h => by simpa only [pow_zero,one_smul] using h U)
    rw [hr₀,hw₀,hs₀,ends_one] at e
    exact ⟨-C 0 U,by rw [← ntrL_apply,map_neg,ntrL_apply,h₀,neg_zero],by rw [map_neg,e]⟩
  case succ n ih =>
    have hzero : C 0 = 0 := by
      refine LinearMap.ext fun U => centered_unique (h₀ U) ?_
      have hh := ((analyticAt_id.pow (n+1)).fun_smul (hf U)).continuousAt
      have e := limit_eq (hc.ends hr hw hs U).continuousAt hh
        (he.mono fun _ h => h U)
      simp only [hr₀,hw₀,hs₀,ends_one,Pi.pow_apply,id_eq,zero_pow (Nat.succ_ne_zero n),zero_smul] at e
      exact neg_eq_zero.mp e
    obtain ⟨D,hd,hd'⟩ := hc.divide hzero
    apply ih hd
    · filter_upwards [ht,self_mem_nhdsWithin] with z h hz U
      have e := h U
      rw [hd',LinearMap.smul_apply,ntr_smul] at e
      exact (mul_eq_zero.mp e).resolve_left hz
    · filter_upwards [he,self_mem_nhdsWithin] with z h hz U
      have e := h U
      rw [hd',map_smul,pow_succ',← smul_smul] at e
      exact smul_right_injective _ (show z ≠ 0 from hz) e

end Kpz.Yangian.Range.Crossing
