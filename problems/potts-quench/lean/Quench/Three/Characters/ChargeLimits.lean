module

public import Quench.Three.Characters.ChargePairing

/-!
# The torus formula in each cyclic colour sector

Each nontrivial charge has one copy of each charged character.
Both neutral families occur in the trivial sector. The equalities
hold in the limit with derivatives of every fixed order.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Spectral
open scoped Classical Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
    {S : ∀ i, RowSpectrum Colour (N i)}

open FourPhase

def neutralCoefficient (i : Index) : ℂ := if first i then 0 else 1
def chargeCoefficient (i : Index) : ℂ := if first i then 1/2 else 0

theorem Label.neutral_iff (a : Label) : a.Neutral ↔ first a.family = false := by
  obtain ⟨i,m,k⟩ := a
  fin_cases i <;> norm_num [Label.Neutral,first]

variable (R : ∀ i, CycleBasis (N i))

theorem resolved_neutral (hn : Tendsto N l atTop) :
    Resolved (l := l) (fun i => (R i).toRowSpectrum) (fun i => (R i).select 1)
      (fun a => neutralCoefficient a.family) := by
  refine ⟨fun i j => ?_,fun a => ?_,fun a => ?_⟩
  · unfold CycleBasis.select
    dsimp only
    split <;> simp
  · unfold neutralCoefficient
    dsimp only
    split <;> simp
  filter_upwards [hn.eventually a.matching_sector] with i hi
  intro j hj
  have h := hi ((R i).level j) ((mem_window _ _ _).mp hj)
  rw [a.neutral_iff] at h
  unfold CycleBasis.select neutralCoefficient
  change (if ((R i).level j).Neutral then (1:ℂ) else 0) = _
  rw [h]
  cases first a.family <;> simp

theorem resolved_charged (hn : Tendsto N l atTop) :
    Resolved (l := l) (fun i => (R i).toRowSpectrum) (fun i => (R i).charged)
      (fun a => chargeCoefficient a.family) := by
  refine ⟨fun i j => ?_,fun a => ?_,fun a => ?_⟩
  · unfold CycleBasis.charged
    dsimp only
    split <;> norm_num
  · unfold chargeCoefficient
    dsimp only
    split <;> norm_num
  filter_upwards [hn.eventually a.matching_sector] with i hi
  intro j hj
  have h := hi ((R i).level j) ((mem_window _ _ _).mp hj)
  rw [a.neutral_iff] at h
  unfold CycleBasis.charged chargeCoefficient
  rw [h]
  cases first a.family <;> simp

variable [l.NeBot] {u y : ℝ} {U Y : ι → ℝ}

theorem neutral_limit (hn : Tendsto N l atTop)
    (hu : Tendsto U l (𝓝 u)) (hy : Tendsto Y l (𝓝 y)) (hp : 0 < y) (k m : ℕ) :
    Tendsto (fun i => mixed k m (ringMoment (R i).toRowSpectrum ((R i).select 1) 0 0)
      (U i) (Y i)) l (𝓝 (mixed k m (characterSum neutralCoefficient) u y)) :=
  Resolved.characters _ (resolved_neutral R hn) hn hu hy hp k m

theorem charge_limit {ζ : ℂ} (hz : ζ^3 = 1) (hne : ζ ≠ 1) (hn : Tendsto N l atTop)
    (hu : Tendsto U l (𝓝 u)) (hy : Tendsto Y l (𝓝 y)) (hp : 0 < y) (k m : ℕ) :
    Tendsto (fun i => mixed k m (ringMoment (R i).toRowSpectrum ((R i).select ζ) 0 0)
      (U i) (Y i)) l (𝓝 (mixed k m (characterSum chargeCoefficient) u y)) := by
  simp only [CycleBasis.equal_halves _ hz hne]
  exact Resolved.characters _ (resolved_charged R hn) hn hu hy hp k m

end Quench.Potts.Three.Modular
end
