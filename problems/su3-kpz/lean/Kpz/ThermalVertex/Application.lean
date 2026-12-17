import Kpz.ThermalVertex.LaxGood

/-!
# From scattering estimates to physical current response

Every sufficiently large register supplies a cut by actual finite
sweeps. Uniformity of the spin estimates is needed as its size
increases. Summability of the residual register is only used one
gate at a time.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B t u c C K : ℝ} {v : Fin N → ℝ}

open Filter Topology
open scoped InnerProductSpace

variable [NeZero d] {η : Bond d} {β σ : ℝ} {h : Two d} {y : Fin N → ℝ}
    {ι : ℕ → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ j, Nonempty (ι j)]

theorem physicalResponses (g : GibbsLimit η β) (A : ∀ s, Rep G (ι s))
    (he : η.h = toCfg h) (hi : Invariant V h) (hy : y ≠ 0)
    (ht : Test V h σ (V.act y)) (hv : V.act v ≠ 0) (hB : 1 ≤ B)
    (hR : ∀ᶠ Λ : ℝ in atTop, ∀ᶠ s : ℕ in atTop, ∃ R : Gate (ι s) d,
      Nonempty (Train η R) ∧ Fresh η β R ∧ Nonempty (SpinInput η V v (A s) R) ∧
      Good V v (A s) R s Λ B) :
    g.PhysicalResponses (V.act v) (ThermalCurrent.weight η (V.act v) σ β) := by
  obtain ⟨T⟩ := scale_exists η β
  let L := law η β T
  let q := V.act v
  let χ := g.susceptibility q
  have hp : 0 < χ := g.susceptibility_positive q (V.trace_act v) hv
  have hL : 0 < L.c := L.cpos
  obtain ⟨D,hd⟩ := costs B η q L χ (ThermalCurrent.weight η q σ β)
  refine ⟨L.c⁻¹/χ * B⁻¹,D,by positivity,hd.positive,?_⟩
  filter_upwards [eventually_ge_atTop 1,hR] with Λ hΛ hr
  have hh : ∀ᶠ s : ℕ in atTop, ∃ C : g.PhysicalCut q, ∃ R : Gate (ι s) d,
      Fresh η β R ∧ Nonempty (SpinInput η V v (A s) R) ∧
      Good V v (A s) R s Λ B ∧ Realizes R ((A s).act v) C := by
    filter_upwards [hr] with s h'
    obtain ⟨R,hs,hf,⟨X⟩,hg⟩ := h'
    obtain ⟨U⟩ := hs
    obtain ⟨C,hc,hb,hq⟩ := hf.physicalCut U g (invariant_conserves he hi v) hp
      (rotates_act X.rot v)
    exact ⟨C,R,hf,⟨X⟩,hg,⟨hc,hb,hq⟩⟩
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 (hh.and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Λ^2))))
  have hn : Nonempty (g.PhysicalCut q) := (hs₀ s₀ le_rfl).1.nonempty
  have hc (s : ℕ) (hs : s₀ ≤ s) := (hs₀ s hs).1
  choose! C hC using hc
  refine ⟨packetCost B L D χ Λ,1/Λ^2,packetCost_pos ..,by positivity,
    s₀,C,Eventually.of_forall fun k s hs hk => ?_⟩
  obtain ⟨R,hf,⟨X⟩,hg,hc⟩ := hC s hs
  obtain ⟨hw,hj,hb⟩ := hg.response X he hi hy ht hp T hd hΛ (hs₀ s hs).2 hk hf hc
  exact ⟨Eventually.of_forall hw,hj,hb⟩

variable {S : Kpz.LaxFamily.Setting N d} {F : LaxData S ι}

theorem lax_rows (β : ℝ) (he : η.h = toCfg S.h) (hv : S.V.act v ≠ 0)
    (hx : F.κX ≠ 0) (h₁ : F.R1) (h₂ : F.R2) (h₅ : F.R5) (h₈ : F.R8) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ Λ : ℝ in atTop, ∀ᶠ s : ℕ in atTop, ∃ R : Gate (ι s) d,
      Nonempty (Train η R) ∧ Fresh η β R ∧ Nonempty (SpinInput η S.V v (F.aux s) R) ∧
      Good S.V v (F.aux s) R s Λ B := by
  obtain ⟨H⟩ := family_size F h₈
  obtain ⟨B,hB,hg⟩ := good_of_lax H h₁ hx v (fun h => hv (by rw [h,S.V.act_zero]))
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop 1] with Λ hΛ
  filter_upwards [H.eventually_good] with s hs
  have ht := suthGate_lax F h₁ h₂ hs.start (Λ*s)
  obtain ⟨M,w,hm,h⟩ := ht.sutherland
  exact ⟨laxGate F h₁ s hs.start (Λ*s),
    Train.of_gate ⟨⟨M,w,he.trans hm,h⟩,ht.real_part,ht.site_trace⟩,
    lax_fresh F h₁ hs.start (Λ*s) η β h₅,
    lax_input F h₁ hs.start (Λ*s) he h₅ hs.variance hv,hg s hs Λ hΛ⟩

end Kpz.ThermalVertex
