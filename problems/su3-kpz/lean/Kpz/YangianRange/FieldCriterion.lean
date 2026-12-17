import Kpz.YangianRange.FieldDirections

/-!
# Quantitative alternative for arbitrary finite-range densities

Failure of the split endpoint criterion implies a uniform linear
lower bound for the mean square on all sufficiently long intervals.
The test is finite whenever the interval representative is given by
a density and two fixed endpoint corrections.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}

theorem failure_linear {f : ℕ → ℝ} (h : ¬ Small f) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, c * (L:ℝ) ≤ f L := by
  let g := fun L : ℕ => ENNReal.ofReal (f L / L)
  have hh : 0 < liminf g atTop := pos_iff_ne_zero.mpr h
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  refine ⟨a.toReal,ENNReal.toReal_pos ha.ne' (ne_top_of_lt ha'),?_⟩
  filter_upwards [eventually_lt_of_lt_liminf ha',eventually_ge_atTop 1] with L hL hl
  exact (le_div_iff₀ (by positivity : 0 < (L:ℝ))).mp (ENNReal.toReal_lt_of_lt_ofReal hL).le

theorem endpoint_failure_linear (hv : V.act v ≠ 0) (he : Ends (fun L => F L - interval A L))
    (hh : Aᴴ = A) (hz : ntr A = 0)
    (h : ¬ Ends (fun L => adM (F L) (ordered V (V.act v) L))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      c * (L:ℝ) ≤ ms (adM (F L) (ordered V (V.act v) L)) :=
  failure_linear (mt (pair_iff_ends hv he hh hz).mp h)

theorem pair_iff_local (hv : V.act v ≠ 0) (he : Ends (fun L => F L - interval A L))
    (hh : Aᴴ = A) (hz : ntr A = 0) :
    PairTest V F v ↔ ∃ (w : Fin N → ℝ) (B : Obs d (m+1)),
      Commute (V.act w) (V.act v) ∧ Canonical B ∧
      Represents V B (fun L => F L - sumSpin (V.act w) L) ∧
      Difference (adM B (ordered V (V.act v) (m+1))) := by
  constructor
  · intro ht
    obtain ⟨w,B,hm,_,_,hc,hr,hs⟩ := ht.remove_field hv he hh hz
    exact ⟨w,B,hm,hc,hr,(hr.test_local v).mp hs⟩
  rintro ⟨w,B,hm,_,hr,hb⟩
  exact (pair_sub_field hm).mp ((hr.test_local v).mpr hb)

end Kpz.Yangian.Range
