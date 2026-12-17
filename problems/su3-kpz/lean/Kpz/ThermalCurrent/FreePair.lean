import Kpz.ThermalCurrent.FreeCovariance
import Kpz.ThermalCurrent.FreeMean

/-!
# Pairings of the physical cut from finite unitary sweeps

The thermal Hilbert space uses connected correlations and normalizes
each charge by the square root of the susceptibility. Tracing out
the register at the end of the two sweeps gives an ordinary Gibbs
pairing divided by that susceptibility. This holds at each fixed
signed separation.
-/

noncomputable section

open Matrix Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d}

variable {N : ℕ} {D : LieAlg N} {A : Rep D α} {V : Rep D (Fin d)}
    {Q : Matrix α α ℂ} {q : One d} {h : Two d} {C : G.PhysicalCut q}

omit [Nonempty α] in
theorem unscale_charge {v : ℕ → Loc d} {x : G.form.H} (hp : 0 < G.susceptibility q)
    (hx : Tendsto (fun k => (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) •
      G.form.embed (v k)) atTop (𝓝 x)) :
    Tendsto (fun k => G.form.embed (v k)) atTop
      (𝓝 ((Real.sqrt (G.susceptibility q):ℂ) • x)) := by
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  simpa only [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hs, one_smul]
    using hx.const_smul (Real.sqrt (G.susceptibility q):ℂ)

namespace Realizes

variable (hC : Realizes R Q C) (hf : Fresh η β R) (hp : 0 < G.susceptibility q)
    (he : η.h = toCfg h) (hi : Invariant V h) (hr : Rotates R A V)
    (S : LaxData.Sectors A.T) (hQ : ntr Q = 0)

include hC hf hp he hi hr S hQ

theorem free_test {X : ∀ t : ℕ, Joint α d (edges t+1)} {v : ℕ → Loc d}
    {x : G.form.H} (hX : LocalApproximation η β X v)
    (hx : Tendsto (fun k => (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) •
      G.form.embed (v k)) atTop (𝓝 x)) (a : ℤ) :
    Tendsto (fun t =>
        ntr (Block.freeState η β (edges t+1) * ptrA ((X t)ᴴ * boxRegister R Q a t)) /
          (G.susceptibility q:ℂ)) atTop (𝓝 ⟪x,G.form.T a C.b⟫_ℂ) := by
  have hy : Tendsto (fun k => G.form.embed (translate a (finiteRegister R Q k))) atTop
      (𝓝 ((Real.sqrt (G.susceptibility q):ℂ) • G.form.T a C.b)) := by
    simpa only [Function.comp_def,map_smul,InvariantForm.T_embed] using
      ((G.form.T a).continuous.tendsto _).comp (unscale_charge hp hC.spin)
  have h := (free_pair hX (translated_register Q hf a) (unscale_charge hp hx) hy).div_const
    (G.susceptibility q:ℂ)
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,
    Real.mul_self_sqrt hp.le,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')] at h
  refine h.congr' ?_
  filter_upwards [hr.free_pairing S he hi β hQ a X] with t ht
  rw [ht]

theorem free_current (a : ℤ) :
    Tendsto (fun t => ntr (Block.freeState η β (edges t+1) *
      ptrA ((siteHom α _ (padL d 0 (edges t+1) (t+1) 2 (η.jcur2 q)))ᴴ *
        boxRegister R Q a t)) / (G.susceptibility q:ℂ)) atTop
      (𝓝 ⟪G.normalizedCurrent q,G.form.T a C.b⟫_ℂ) := by
  refine (hC.free_test hf hp he hi hr S hQ (local_fixed α (spinCurrent η q))
    tendsto_const_nhds a).congr' (Eventually.of_forall fun t => ?_)
  have ht : inBox t 0 (spinCurrent η q) = padL d 0 (edges t+1) (t+1) 2 (η.jcur2 q) := by
    rw [← Bond.padL_shift 0 (-(t+1:ℤ)),padL_apply]
    change toMat (0-(t+1:ℤ)) (edges t+1) (emb 0 2 (η.jcur2 q)) = _
    rw [show 0 + -(t+1:ℤ) + ((t+1:ℕ):ℤ) = 0 by omega,sub_eq_add_neg]
  rw [siteBox, ht]

theorem free_spin (a : ℤ) :
    Tendsto (fun t => ntr (Block.freeState η β (edges t+1) *
      ptrA ((prefixRegister R Q (edges t+1) (t+1+1))ᴴ * boxRegister R Q a t)) /
        (G.susceptibility q:ℂ)) atTop (𝓝 ⟪C.b,G.form.T a C.b⟫_ℂ) := by
  refine (hC.free_test hf hp he hi hr S hQ (hf.register Q) hC.spin a).congr'
    (Eventually.of_forall fun t => ?_)
  rfl

end Realizes
end Kpz.ThermalCurrent
