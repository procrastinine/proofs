import Kpz.YangianRange.CrossingInfinity

/-!
# Crossing in inverse rapidity

A shift by c in rapidity becomes the map z ↦ z/(1+cz). The gate and
its inverse are regular at zero, so the finite exceptional set of
the crossing pencil disappears on a punctured neighbourhood.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "A" => auxHom (Fin d) ι
local notation "P" => siteHom (Fin d) ι
local notation "Jt" => PairM (Fin d) ι

def weight (c z : ℂ) := (1+c*z)⁻¹

def move (c z : ℂ) := z * weight c z

lemma weight_zero (c : ℂ) : weight c 0 = 1 := by simp [weight]

lemma move_zero (c : ℂ) : move c 0 = 0 := by rw [move,zero_mul]

lemma weight_deriv (c : ℂ) : HasDerivAt (weight c) (-c) 0 := by
  have h : HasDerivAt (fun z => 1 + c * z) c 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul c).const_add 1
  simpa [weight] using! h.inv (by simp)

lemma move_deriv (c : ℂ) : HasDerivAt (move c) 1 0 := by
  simpa [move,weight_zero] using! (hasDerivAt_id' (0:ℂ)).mul (weight_deriv c)

lemma move_tendsto (c : ℂ) : Tendsto (move c) (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by
  have h := (move_deriv c).continuousAt.tendsto
  rw [move_zero] at h
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨h.mono_left nhdsWithin_le_nhds,?_⟩
  have hn := (weight_deriv c).continuousAt.eventually_ne (by rw [weight_zero]; exact one_ne_zero)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hn]
    with z hz hp
  exact mul_ne_zero (show z ≠ 0 from hz) hp

lemma move_inv {z : ℂ} (hz : z ≠ 0) (c : ℂ) : (move c z)⁻¹ = z⁻¹ + c := by
  rw [move,weight,mul_inv,inv_inv,mul_add,mul_one,mul_left_comm,inv_mul_cancel₀ hz,mul_one]

lemma inverse_regular {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [HasSummableGeomSeries E] {f : ℂ → E} (hf : AnalyticAt ℂ f 0) (h : f 0 = 1) :
    AnalyticAt ℂ (fun z => Ring.inverse (f z)) 0 := by
  have hh : AnalyticAt ℂ Ring.inverse (f 0) := by
    rw [h]; exact analyticAt_inverse (1 : Eˣ)
  exact hh.comp hf

lemma inverse_near {E : Type*} [NormedRing E] [HasSummableGeomSeries E] {f : ℂ → E}
    (hf : ContinuousAt f 0) (h : f 0 = 1) :
    ∀ᶠ z in 𝓝 (0:ℂ), f z * Ring.inverse (f z) = 1 ∧ Ring.inverse (f z) * f z = 1 := by
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), IsUnit (f z) :=
    hf.eventually (Units.isOpen.eventually_mem (by change IsUnit (f 0); rw [h]; exact isUnit_one))
  exact hh.mono fun z hz => ⟨Ring.mul_inverse_cancel _ hz,Ring.inverse_mul_cancel _ hz⟩

lemma reversed {M W : Jt} {u : ℂ} {Y : Fin N → Mat ι} (hm : relation V Y u M)
    (hr : M * W = 1) (hl : W * M = 1) : relation V Y (-u) W := by
  intro a
  have he := congrArg (fun Z => W * Z * W) (hm a)
  simp only [ad_apply,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    mul_smul_comm,smul_mul_assoc] at he
  simp only [mul_assoc,hr,mul_one,← mul_assoc W M,hl,one_mul] at he
  rw [neg_smul,ad_apply,← smul_neg,neg_sub,he,add_comm]


namespace Germ

variable {Q : RationalSquare V} (g : Germ Q)

def W (z : ℂ) : Two d := Ring.inverse (g.R z)

lemma analytic_W : AnalyticAt ℂ g.W 0 := inverse_regular g.regular g.origin

lemma origin_W : g.W 0 = 1 := by rw [W,g.origin,Ring.inverse_one]

lemma unit : ∀ᶠ z in 𝓝 (0:ℂ), g.R z * g.W z = 1 ∧ g.W z * g.R z = 1 :=
  inverse_near g.regular.continuousAt g.origin

lemma inverse_data : ∀ᶠ z in 𝓝[≠] (0:ℂ),
    Conserves V (g.W z) ∧ relation V V.T (-z⁻¹) (g.W z) := by
  filter_upwards [g.data,eventually_nhdsWithin_of_eventually_nhds g.unit] with z h u
  refine ⟨fun a => ?_,reversed h.2 u.1 u.2⟩
  have hh := congrArg (fun M => g.W z * M * g.W z) (h.1 a).eq
  simp only [mul_assoc,u.1,mul_one,← mul_assoc (g.W z) (g.R z),u.2,one_mul] at hh
  exact hh.symm

theorem crossing [NeZero d] :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), Contracts (g.R z) (g.W (move (shift G) z)) := by
  have hi : Tendsto (fun x : ℂ => x⁻¹) (𝓝[≠] 0) cofinite :=
    inv_injective.tendsto_cofinite.mono_left (nhdsNE_le_cofinite 0)
  filter_upwards [g.data,(move_tendsto (shift G)).eventually g.inverse_data,
    hi.eventually (crossed V),self_mem_nhdsWithin] with z h j p hz
  refine p _ _ h.1 j.1 h.2 ?_
  rw [← move_inv (show z ≠ 0 from hz)]
  exact j.2

end Germ

end Kpz.Yangian.Range.Crossing
