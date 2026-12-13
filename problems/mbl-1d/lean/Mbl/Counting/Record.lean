module

public import Mbl.Retention.Spin
public import Mathlib.Topology.Order.OrderClosed

/-!
# A record of one spin in the limit of long observation windows

The bound on transfer need only hold for arbitrarily late windows.
When it comes from a conserved correction in finite volumes, we pass
to the volume limit at each fixed time window first.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Retention

open Filter Topology

variable {I V : Type*} {l : Filter I} {v : Filter V}
    {M : I → ℝ} {p : I → ℝ → ℝ} {m D R ε : ℝ}

universe u

/-- The two-time measurements exist on every finite array of sites. -/
def Window (D : ℝ) (p : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ k n : ℕ, 0 < k → 0 < n → Nonempty (Mbl.Retention.Experiment.{u} k n D p M)

/-- A fixed excess over one half in a fixed range at arbitrarily
late windows forces a positive limiting spin memory. -/
theorem record (hD : 0 ≤ D) (hD2 : 2 ≤ D^2) (hR : 0 ≤ R) (he : 0 < ε)
    (hw : ∀ᶠ i in l, Window.{u} D (p i) (M i)) (hM : Tendsto M l (𝓝 m))
    (hp : ∃ᶠ i in l, 1/2 + ε ≤ p i R) : 0 < m := by
  have he' : ε ≤ 1 := by
    obtain ⟨i,hi,h⟩ := (hp.and_eventually hw).exists
    obtain ⟨e⟩ := h 1 1 one_pos one_pos
    let _ := e.meas
    let _ := e.prob
    rw [← e.stationary 0 R] at hi
    have hb : e.μ.real {ω | |e.X 0 ω| ≤ R} ≤ 1 :=
      (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ
    linarith
  obtain ⟨c,hc,h⟩ := Mbl.Retention.spin_memory.{u} hD hD2 he he'
  have hb : c / (1 + R)^2 ≤ m := by
    apply ge_of_tendsto_of_frequently hM
    exact (hp.and_eventually hw).mono fun i h₀ =>
      h hR h₀.2 h₀.1
  exact lt_of_lt_of_le (by positivity) hb

/-- When memory vanishes at least half of the transfer distribution
must escape every fixed range, up to any positive tolerance. -/
theorem escape (hD : 0 ≤ D) (hD2 : 2 ≤ D^2) (hR : 0 ≤ R) (he : 0 < ε)
    (hw : ∀ᶠ i in l, Window.{u} D (p i) (M i)) (hM : Tendsto M l (𝓝 0)) :
    ∀ᶠ i in l, p i R < 1/2 + ε := by
  have hn : ¬∃ᶠ i in l, 1/2 + ε ≤ p i R :=
    fun h => lt_irrefl (0 : ℝ) (record hD hD2 hR he hw hM h)
  exact (not_frequently.mp hn).mono fun _ h => lt_of_not_ge h

variable {q : V → ℝ} {f : V → I → ℝ → ℝ} {a b d σ : ℝ}

/-- A common correction cost on a fraction b of samples along a
subsequence leaves any smaller probability a in a fixed interval.
Only the transfer probabilities at fixed windows pass to the limit. -/
theorem fixed_range (hab : a < b) (hσ : 0 < σ)
    (hq : ∃ᶠ j in v, b ≤ q j)
    (hfin : ∀ j i R, 0 < R → q j - 4*d^2/(σ^2*R^2) ≤ f j i R)
    (hvol : ∀ᶠ i in l, ∀ R, 0 < R → Tendsto (fun j => f j i R) v (𝓝 (p i R))) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in l, a ≤ p i R := by
  let R := 1 + 4*d^2 / ((b-a)*σ^2)
  have hpos : 0 < (b-a)*σ^2 := mul_pos (sub_pos.mpr hab) (by positivity)
  have hR : 1 ≤ R := le_add_of_nonneg_right (div_nonneg (by positivity) hpos.le)
  have hr := zero_lt_one.trans_le hR
  have hsmall : 4*d^2/(σ^2*R^2) ≤ b-a := by
    rw [div_le_iff₀ (by positivity : 0 < σ^2*R^2), ← mul_assoc, mul_comm ((b-a)*σ^2)]
    apply (div_le_iff₀ hpos).mp
    exact (le_add_of_nonneg_left zero_le_one).trans (show R ≤ R^2 by nlinarith)
  refine ⟨R,hr,hvol.mono fun i hi => ge_of_tendsto_of_frequently (hi R hr) ?_⟩
  exact hq.mono fun j hj => by linarith only [hsmall, hj, hfin j i R hr]

/-- This implication does not assume convergence of the conserved
projection, or commute the volume and late-time limits. -/
theorem one_cut [l.NeBot] (hD : 0 ≤ D) (hD2 : 2 ≤ D^2)
    (hb : 1/2 < b) (hσ : 0 < σ)
    (hq : ∃ᶠ j in v, b ≤ q j)
    (hfin : ∀ j i R, 0 < R → q j - 4*d^2/(σ^2*R^2) ≤ f j i R)
    (hvol : ∀ᶠ i in l, ∀ R, 0 < R → Tendsto (fun j => f j i R) v (𝓝 (p i R)))
    (hw : ∀ᶠ i in l, Window.{u} D (p i) (M i)) (hM : Tendsto M l (𝓝 m)) : 0 < m := by
  let δ := (b - 1/2) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨R,hR,hp⟩ := fixed_range (show 1/2 + δ < b by unfold δ; linarith) hσ hq hfin hvol
  exact record hD hD2 hR.le hδ hw hM hp.frequently

end Mbl.Counting.Retention
