import Kpz.ThermalTransport.Graph

/-!
# Physical cuts obtained from finite sweeps

The local commutator determines time evolution by analyticity of local
observables. Consequently a row defined by its finite sweeps commutes
with the thermal dynamics, and the register sweep gives its physical
cut whenever the gate conserves the sum of the two charges.
-/

noncomputable section
open Filter Matrix Kpz.Setting Kpz.Rows Kpz.Singlet Kpz.Lax Kpz.Yangian Kpz.CurrentBound
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

namespace InvariantForm

variable (F : InvariantForm η)

/-- A weak intertwining identity on local tests suffices by
analyticity of local observables. -/
theorem commute_of_pairing (M : F.H →L[ℂ] F.H)
    (h : ∀ v w, ⟪F.embed (η.Kloc v),M (F.embed w)⟫_ℂ =
      ⟪F.embed v,M (F.embed (η.Kloc w))⟫_ℂ) (t : ℝ) :
    M * F.U t = F.U t * M := by
  refine ContinuousLinearMap.ext fun y => F.analytic.intertwine F.analytic M ?_ t y
  intro a b
  obtain ⟨v,rfl⟩ := F.embed.surjective_rangeRestrict a
  obtain ⟨w,rfl⟩ := F.embed.surjective_rangeRestrict b
  rw [F.K_embed,F.K_embed]
  exact h v w

/-- A bounded map that intertwines the generator on the local core
intertwines the entire evolution. -/
theorem commute_of_generator (M : F.H →L[ℂ] F.H)
    (h : ∀ v, IsGen F.U (M (F.embed v)) (M (F.embed (η.Kloc v)))) (t : ℝ) :
    M * F.U t = F.U t * M :=
  F.commute_of_pairing M (fun v w => (F.isGen v).inner_eq F.group (h w)) t

end InvariantForm

namespace GibbsLimit

variable {G : GibbsLimit η β} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}

theorem Row.time (A : G.Row R) (hs : SuthGate R η) (t : ℝ) :
    A.op * G.form.U t = G.form.U t * A.op :=
  G.form.commute_of_generator A.op (A.generator hs) t

/-- A physical cut, including the strong flux identity, obtained by
sweeping the auxiliary generator from the indicated bond. -/
def Row.physicalCut (A : G.Row R) (hs : SuthGate R η) {Q : Matrix α α ℂ}
    {q : One d} (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (hg : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    {b : G.form.H} (hb : Tendsto (fun n => G.form.embed (finiteRegister R Q n)) atTop (𝓝 b)) :
    G.PhysicalCut q :=
  G.cutOfGradient q hc hp A.op b A.contraction A.spatial (A.time hs) (A.gradient hg hb)

/-- Existence with both limiting formulas retained. -/
theorem SweepLimit.physicalCut (h : G.SweepLimit R) (hs : SuthGate R η) {Q : Matrix α α ℂ}
    {q : One d} (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (hg : Commute R.R (auxHom α (Fin d) Q + siteHom α (Fin d) q))
    (hQ : CauchySeq (fun n => G.form.embed (finiteRegister R Q n))) :
    ∃ C : G.PhysicalCut q,
      (∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop (𝓝 (C.T (G.form.embed a)))) ∧
      Tendsto (fun n => (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) •
        G.form.embed (finiteRegister R Q n)) atTop (𝓝 C.b) := by
  obtain ⟨A⟩ := h.row
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hQ
  exact ⟨A.physicalCut hs hc hp hg hb,A.finite_limit,hb.const_smul _⟩

end GibbsLimit
end Kpz.ThermalTransport
