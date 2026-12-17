import Kpz.YangianRange.CrossingPath

/-!
# Removing a zero of the difference of insertions

If the image of a regular insertion vanishes at the origin, its
constant term acts only on the auxiliary spin. The spin pairing
of the first coefficient detects its commutators with that spin.
When this pairing vanishes, the constant term is scalar and can
be subtracted as a multiple of the shorter row, in the exact kernel.
Dividing by inverse rapidity and iterating gives an ordinary
difference of translates at the first nonzero order.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

omit [NeZero d] in
lemma regular_ad {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ℂ → Mat ι}
    (hx : AnalyticAt ℂ X 0) (hy : AnalyticAt ℂ Y 0) :
    AnalyticAt ℂ (fun z => adM (X z) (Y z)) 0 :=
  (hx.fun_mul hy).fun_sub (hy.fun_mul hx)

lemma slope_remove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : f 0 = 0) (z : ℂ) : f z = z • dslope f 0 z := by
  simpa only [hf,zero_add] using step_eq f z

namespace Germ

variable {Q : RationalSquare V} (g : Germ Q)

omit [NeZero d] in
lemma couple_slope (a : Fin N) (z : ℂ) :
    couple (V.T a) (g.R z) = z • couple (V.T a) (dslope g.R 0 z) := by
  rw [step_eq g.R z,g.origin,couple,Matrix.mul_add,mul_smul_comm,trR_add,
    trR_smul,← couple,couple_id,zero_add]
  rfl

variable {X : ℂ → register d m} {Y : ℂ → register d (m+1)}

lemma at_zero (hx : AnalyticAt ℂ X 0) (hy : AnalyticAt ℂ Y 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), cut (g.R z) (X z) = Y z) :
    cut 1 (X 0) = Y 0 := by
  rw [← g.origin]
  exact limit_eq (regular_cut g.regular hx).continuousAt hy.continuousAt he

theorem zero_scalar (hv : V.cT ≠ 0) (hx : AnalyticAt ℂ X 0)
    (hy : AnalyticAt ℂ Y 0) (hp : ∀ a, spinProbe (V.T a) (Y 0) = 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), cut (g.R z) (X z) = z • Y z) :
    ∃ c : ℂ, X 0 = c • 1 := by
  have h₀ := g.at_zero hx (analyticAt_id.fun_smul hy) he
  rw [id_eq,zero_smul] at h₀
  rw [cut_kernel h₀]
  suffices ∃ c : ℂ, trR (X 0) = c • 1 by
    obtain ⟨c,hc⟩ := this
    exact ⟨c,by rw [hc,map_smul,map_one]⟩
  apply V.irred
  intro a
  let B := fun z => couple (V.T a) (dslope g.R 0 z)
  have hb : AnalyticAt ℂ B 0 :=
    regular_linear trRL (analyticAt_const.fun_mul (g.regular.dslope 0))
  have htr : AnalyticAt ℂ (fun z => trR (X z)) 0 :=
    regular_linear (E:=register d m) (F:=One d) trRL hx
  have hu : AnalyticAt ℂ (fun z => adM (trR (X z)) (B z)) 0 :=
    regular_ad (ι:=Fin d) htr hb
  have hu' : AnalyticAt ℂ (fun z => spinProbe (V.T a) (Y z)) 0 :=
    regular_linear (E:=register d (m+1)) (F:=One d) (spinProbe (V.T a)) hy
  have h : adM (trR (X 0)) (B 0) = spinProbe (V.T a) (Y 0) := by
    refine limit_eq hu.continuousAt hu'.continuousAt ?_
    filter_upwards [he,g.data,self_mem_nhdsWithin] with z hh hd hz
    have e := congrArg (spinProbe (V.T a)) hh
    rw [map_smul,spin_cut hd.1,g.couple_slope,map_smul] at e
    exact smul_right_injective _ (show z ≠ 0 from hz) e
  rw [hp,show B 0 = _ from g.leading_couple a,map_smul] at h
  exact sub_eq_zero.mp ((smul_eq_zero_iff_right
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hv))).mp h)

theorem lift_order (hv : V.cT ≠ 0) (hy : AnalyticAt ℂ Y 0)
    (hp : ∀ a, spinProbe (V.T a) (Y 0) = 0)
    (n : ℕ) (hx : AnalyticAt ℂ X 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), cut (g.R z) (X z) = z^n • Y z) :
    ∃ Z, cut 1 Z = Y 0 := by
  induction n generalizing X with
  | zero => exact ⟨X 0,g.at_zero hx hy (by simpa only [pow_zero,one_smul] using he)⟩
  | succ n ih =>
    have ha : AnalyticAt ℂ (fun z => z^n • Y z) 0 := (analyticAt_id.pow n).fun_smul hy
    obtain ⟨c,hc⟩ := g.zero_scalar hv hx ha (fun a => by rw [map_smul,hp,smul_zero])
      (by simpa only [pow_succ',smul_smul] using he)
    let D := fun z => X z - c • run (g.R z) m
    have hd : AnalyticAt ℂ D 0 :=
      hx.fun_sub (analyticAt_const.fun_smul (regular_run g.regular m))
    have h₀ : D 0 = 0 := by dsimp [D]; rw [g.origin,run_one,hc,sub_self]
    apply ih (hd.dslope 0)
    filter_upwards [he,self_mem_nhdsWithin] with z he' hz
    have e : cut (g.R z) (D z) = z^(n+1) • Y z := by
      dsimp [D]
      rw [map_sub,map_smul,cut_run,smul_zero,sub_zero,he']
    rw [slope_remove h₀ z,map_smul,pow_succ',← smul_smul] at e
    exact smul_right_injective _ (show z ≠ 0 from hz) e

end Germ
end Kpz.Yangian.Range.Crossing
