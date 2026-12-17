import Kpz.ThermalState.FusionMassBound

/-!
# Green function asymptotics with all rapidity derivatives
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


lemma Fraction.mass_derivative {k : ℕ} {f : ScalarField} (h : Fraction k f)
    (a : Jet.Plane d) (j : ℕ) :
    TailBound (k+j) (fun n => iteratedDeriv j (fun z => (massFactor a n:ℂ)*f n z)) := by
  exact ((h.derivatives j).mass a).congr (h.analytic.mono fun _ _ he =>
    (iteratedDeriv_const_mul _ he.contDiffAt).symm)

lemma TailBound.uniform {ι : Type} [Fintype ι] {f : ι → ScalarField} {k : ℕ}
    (h : ∀ a, TailBound k (f a)) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∀ a n z, cone n z → L ≤ extent n z →
      ‖f a n z‖ ≤ C * ((n:ℝ)+1)^2 / extent n z ^ k ∧
      ‖f a (n+1) z - f a n z‖ ≤ C * ((n:ℝ)+1) / extent n z ^ k := by
  choose C L hc hl using h
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  obtain ⟨R,hR⟩ := (Set.finite_range L).bddAbove
  refine ⟨max D 0,R,le_max_right _ _,fun a n z hx hz => ?_⟩
  have hm : C a ≤ max D 0 := (hD (Set.mem_range_self a)).trans (le_max_left _ _)
  obtain ⟨h₀,h₁⟩ := hl a n z hx ((hR (Set.mem_range_self a)).trans hz)
  have hu := extent_pos n z
  exact ⟨h₀.trans (by gcongr),h₁.trans (by gcongr)⟩

variable {X : Layers d} {M : Means} {b m : ℕ}

def remainderField (X : Layers d) (b m : ℕ) (a : Jet.Plane d) (n : ℕ) (z : ℂ) :=
  view X a n z - ratio d b m * fundamental a n z

theorem LaplaceData.estimate (h : LaplaceData X M b m)
    (he : TraceRelation d M) (hd : 2 ≤ d) (hb : b < d) (j : ℕ) (a : Jet.Plane d) :
    TailBound (5+j) (fun n => iteratedDeriv j (remainderField X b m a n)) := by
  obtain ⟨E,hE,hf⟩ := h.remainder he hd hb a
  have ht : remainderField X b m a = fun n z => (massFactor a n:ℂ) * E n z :=
    funext fun n => funext fun z => hf n z
  rw [ht]
  exact hE.mass_derivative a j

theorem LaplaceData.asymptotic (h : LaplaceData X M b m)
    (he : TraceRelation d M) (hd : 2 ≤ d) (hb : b < d) (j : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∀ (a : Jet.Plane d) n z, cone n z → L ≤ extent n z →
      ‖iteratedDeriv j (remainderField X b m a n) z‖ ≤
        C * ((n:ℝ)+1)^2 / extent n z ^ (5+j) ∧
      ‖iteratedDeriv j (remainderField X b m a (n+1)) z -
        iteratedDeriv j (remainderField X b m a n) z‖ ≤
        C * ((n:ℝ)+1) / extent n z ^ (5+j) :=
  TailBound.uniform (h.estimate he hd hb j)

end Kpz.ThermalState.Fusion
