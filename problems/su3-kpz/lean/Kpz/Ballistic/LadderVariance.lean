import Kpz.Ballistic.LevelEmbedding
import Kpz.Ballistic.ScaledRegister

/-!
# Concentration on a direct sum

When the top level dominates the earlier maxima by at least a
constant times the distance in level, the joint spectral comparison
extends to the whole register. The same Gibbs variance estimate as
for an irreducible spin then applies.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps
open Kpz.ThermalCurrent.ShortRoot

variable {h c C : ℝ} (T : Ladder V h) {s j : ℕ}

lemma ladder_dev (hc : 0 < c) (hC : 0 < C) (hs : Splits 𝔤 p q C)
    (hq : q ∈ Drude.center 𝔤 p) (hh : Separated T p c s) :
    deviation (-(allLevels T s).act p) 1 ((allLevels T s).act q) ≤
      ((changeBound 𝔤 q + C * changeBound 𝔤 p) / c + C) *
        Real.sqrt (error (Fintype.card (T.Carrier s))) := by
  have hcom := mem_centralizer.mp (Drude.center_le 𝔤 p hq)
  choose I inst hI using (fun j => resolve_two ((T.A j).act_herm p) ((T.A j).act_herm q)
    (Kpz.ThermalOrder.Boundary.commute_of_bracket hcom).symm)
  let R := fun j => Classical.choice (hI j)
  obtain ⟨J,_,⟨S⟩⟩ := resolve_two ((allLevels T s).act_herm p) ((allLevels T s).act_herm q)
    ((allLevels T s).commute hcom)
  obtain ⟨i,hi⟩ := at_peak (R s)
  change (R s).value i false = height T p s at hi
  obtain ⟨u,hu⟩ := on_level T R S (le_refl s) i
  have hp := changeBound_nonneg 𝔤 p
  have hb := changeBound_nonneg 𝔤 q
  apply dev_bound S (by positivity) u
  · intro v
    obtain ⟨j,hj,k,hk⟩ := some_level T R S v
    rw [hk,hu,hi]
    have ht : height T p j ≤ height T p s :=
      sub_nonneg.mp ((mul_nonneg hc.le (sub_nonneg.mpr (by exact_mod_cast hj))).trans (hh j hj))
    exact (le_peak (R j) k).trans ht
  · intro v
    obtain ⟨j,hj,k,hk⟩ := some_level T R S v
    rw [hk,hu,hu,hk,hi]
    exact tower_deficit T R hc hC hs hh i hi hj k

lemma concentration [NeZero d] {φ : ℕ → ℕ} (hc : 0 < c)
    (hφ : ∀ i, Separated T p c (φ i)) :
    Concentrated (allLevels T) p φ := by
  intro q hq
  obtain ⟨C,hC,hs⟩ := splits T.positive.ne' hq
  have hp := changeBound_nonneg 𝔤 p
  have hb := changeBound_nonneg 𝔤 q
  exact ⟨_,by positivity,.of_forall fun i => ladder_dev T hc hC hs hq (hφ i)⟩

end Gaps

end Kpz.Ballistic
