import Kpz.Profile.WaveSegmentGrid
import Kpz.Profile.WaveSquarePhysicalWard
import Kpz.Profile.WaveSquareVariation

/-!
# Resampling on the two incoming sides of the physical square
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} [NeZero n] {l L u y r t h : ℝ} {e : Bool}


variable {a b : ℂ}

omit [NeZero n] in
def observe (a b : ℂ) (A : Table n) :=
  Table.observation 1 (spectral 1 a,spectral 1 b) A

omit [NeZero n] in
def close (e : Bool) (p : Pair n) := completeSquare (order e p)

omit [NeZero n] in
def record (e : Bool) (a b : ℂ) (p : Pair n) := observe a b (close e p)

lemma observe_mem (hl : 0 ≤ l) (a b : ℂ) :
    MemLp (observe a b) 2 (distributionAt n l) := by
  have ha : (spectral 1 a,spectral 1 b) ∈ nonzero := ⟨spectral_ne _ _,spectral_ne _ _⟩
  obtain ⟨s,hs,_,hb⟩ := ((square n hl).local_bound (fun _ => hl)).majorant 1 ha
  obtain ⟨M,hM,hb'⟩ := hb 1
  have hm : AEStronglyMeasurable (observe a b) (distributionAt n l) :=
    (observation_continuous _ _).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  exact hM.mono' (hm.norm.pow 2) (hb'.mono fun A hA =>
    (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hA _ (mem_of_mem_nhds hs)))

lemma observe_mean (hl : 0 ≤ l) (a b : ℂ) :
    (∫ A, observe a b A ∂distributionAt n l) =
      angularMean (distributionAt n l) (Table.loop 1) (a,b) := by
  apply integral_congr_ae
  filter_upwards [(square n hl).factored] with A hA
  rw [observe,Table.observation,hA.back]

lemma close_law (e : Bool) (hy : 0 ≤ y) (hl : 0 ≤ l) :
    MeasurePreserving (close e) (pairLaw n y l) (timed n (update (fun _ => l) e y)) ∧
      ∀ᵐ p ∂pairLaw n y l, (close e p).Factorization ∧ ordered e (close e p) = p := by
  have hm := update_paired n (T := fun _ => l) (fun _ => hl) e hy
  have hh := (actual n (update_nonneg (T:=fun _ => l) (fun _ => hl) e hy)).factored
  obtain ⟨hf,ha⟩ := completeSquare_of_inputs hh hm.preserve
  refine ⟨hf,ha.mono ?_⟩
  intro p hp
  refine ⟨hp.1,?_⟩
  rw [← ordered_pair,close,hp.2,order_twice]

lemma square_law (e : Bool) (hl : 0 ≤ l) :
    MeasurePreserving (close e) (pairLaw n l l) (distributionAt n l) ∧
      ∀ᵐ p ∂pairLaw n l l, (close e p).Factorization ∧ ordered e (close e p) = p := by
  have hx := close_law (n:=n) e hl hl
  rw [show update (fun _ => l) e l = (fun _ => l) by funext i; simp [update]] at hx
  exact hx

theorem scalar_bound (hl : 0 ≤ l) {C : ℝ}
    (hp : ∀ e, LocalBound e (record (n:=n) e a b) l C) :
    (∫ A, ‖observe a b A - angularMean (distributionAt n l) (Table.loop 1) (a,b)‖^2
      ∂distributionAt n l) ≤ 2*l*C := by
  have hf := observe_mem (n:=n) hl a b
  have hm := (square_law (n:=n) false hl).1
  have hh := two_sides (f:=record false a b) (hf.comp_measurePreserving hm) hl
    (hp false) (hp true)
  have hi : (∫ A, record false a b A ∂pairLaw n l l) =
      angularMean (distributionAt n l) (Table.loop 1) (a,b) := by
    rw [← observe_mean hl]
    have h' := hf.aestronglyMeasurable
    rw [← hm.map_eq] at h' ⊢
    exact (integral_map hm.aemeasurable h').symm
  rw [hi] at hh
  exact le_trans (energy_pull (hf.sub (memLp_const _)) hm).ge hh

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
