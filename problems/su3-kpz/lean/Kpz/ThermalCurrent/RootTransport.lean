import Kpz.ThermalCurrent.GradedTransport
import Kpz.ThermalCurrent.VertexRootFamily
import Kpz.ThermalCurrent.VertexRootReality
import Kpz.ThermalCurrent.FrozenBond
import Kpz.Yangian.OpenTest

/-!
# Finite-temperature transport from highest weights

A cominuscule ray and its one-factor restriction data supply the
scales, the scattering grades and the auxiliary exchanges. The two
conjugations come from highest vectors. Only the tracial absorption
estimate remains quantitative at the level of representation data.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Filter Kpz.ThermalRegister Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting N d} {D : ℕ → ℕ} [∀ s, NeZero (D s)]
    {A₀ : ∀ s, Rep S.𝔤 (Fin (D s))}
    {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s)}
    {L I J : Type} [Fintype L] [Fintype I] [Fintype J] {m : ℕ}
    {U : RootBasis S.V L J} {R : ∀ s, 1 ≤ s → RootBasis (A₀ s) L J}
    {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ} {Γ Γ' : LongRoots I L}
    {η : Bond d} {σ : ℝ} {y v : Fin N → ℝ}

namespace RootFamily

variable [Nonempty J] [Nonempty I] (h : RootFamily X U R ω ρ ν Γ Γ')
include h

omit [Nonempty I] in
theorem reality {x : Matrix (Fin d) Unit ℂ} {μ : L → ℝ}
    (hx : U.HighestColumn μ x)
    (hy : y ≠ 0) (ht : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    ∀ᶠ s in atTop, GradedReal S (A₀ s) := by
  filter_upwards [eventually_ge_atTop 1,h.physical] with s hs hp
  obtain ⟨wt,hD,_⟩ := hp hs
  obtain ⟨a,ha⟩ := h.highest s hs
  exact graded_real_of_highest h.frame hx (h.auxiliary s hs) ha hD hy ht hσ

variable {x : Matrix (Fin d) Unit ℂ} {μ : L → ℝ}

/-- The local ordered-pair test and the auxiliary powers give
all transport laws for one fixed but arbitrary inverse temperature. -/
theorem transport (he : η.h = toCfg S.h)
    (hx : U.HighestColumn μ x)
    (ha : ∃ T : ℝ, 0 < T ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      (X s hs).M ≤ T*(s:ℝ)^2*Real.log (2*s))
    (hy : y ≠ 0) (ht : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0)
    (hv : v ≠ 0) (β : ℝ) : ThreeHalves η (S.V.act v) β := by
  exact graded_of_test he hx h.frame.faithful h.frame.chamber (h.graded (h.reality hx hy ht hσ) ha)
    hy ht hσ (S.V.act_ne_zero S.cV_pos v hv) β

variable {k : Two d}

/-- The root and Levi data belong to the site. They work unchanged for
any passing interaction on the same site. In particular the scalar
case is the only exception among solutions of the local equation. -/
theorem transport_iff (hx : U.HighestColumn μ x)
    (ha : ∃ T : ℝ, 0 < T ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      (X s hs).M ≤ T*(s:ℝ)^2*Real.log (2*s))
    (he : η.h = toCfg k) (hi : Invariant S.V k)
    (hy : y ≠ 0) (ht : Test S.V k σ (S.V.act y)) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves η (S.V.act v) β ↔ σ ≠ 0 := by
  constructor
  · intro hc hz
    subst σ
    exact (zero_test_no_transport he hi hy ht _ _).2.2.2 hc
  intro hσ
  have hh : kᴴ = k := by
    apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
    change toCfg kᴴ = toCfg k
    rw [← toCfg_conjTranspose,← he,η.herm]
  let S' := ht.setting S.two_le hh hi hy hσ
  let Y : ∀ s, 1 ≤ s → AbsorbingGraph S' (A₀ s) := fun s hs =>
    { Sec := (X s hs).Sec
      J := (X s hs).J
      P := (X s hs).P
      root := (X s hs).root
      z := (X s hs).z
      labels := (X s hs).labels
      M := (X s hs).M
      absorption := (X s hs).absorption }
  have hr : RootFamily Y U R ω ρ ν Γ Γ' :=
    ⟨h.frame,h.same,h.faithful,h.highest,h.minuscule,h.pairing,h.positive,h.dual_positive,h.labels,
      h.site_simple,h.site_table,h.power_simple,h.power_table,h.dual_simple,h.dual_table,
      h.physical,h.dual,h.products⟩
  exact hr.transport he hx ha hy ht hσ hv β

/-- One subextensive squared commutator on open chains suffices.
Neither invariance nor the local equation is a hypothesis here. -/
theorem transport_of_open (hx : U.HighestColumn μ x)
    (ha : ∃ T : ℝ, 0 < T ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      (X s hs).M ≤ T*(s:ℝ)^2*Real.log (2*s))
    (he : η.h = toCfg k) (hn : ∀ z : ℂ, k ≠ z • 1)
    (hy : y ≠ 0) (hs : Small (Yangian.size S.V η (S.V.act y))) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves η (S.V.act v) β := by
  obtain ⟨σ,hσ,ht⟩ := (open_criterion he S.cV_pos hn hy).mp hs
  exact (h.transport_iff hx ha he (hs.invariant he S.cV_pos hy) hy (ht y) hv β).mpr hσ

end RootFamily
end Kpz.ThermalCurrent
