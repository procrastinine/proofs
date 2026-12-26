import Kpz.ThermalCorrected.PatternTests
import Kpz.ThermalCorrected.PhysicalEnds
import Kpz.ThermalCorrected.JoinCharge
import Kpz.ThermalCorrected.ResponseSeries

/-!
# Rows of a translation-invariant correction

The unitary windows of one correction define a row in every chain. The rows
of different chains agree on common intervals, because each window is
computed from the spins and the corrections inside it. They also satisfy
the conditions used in the finite expansion.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window SpinMoment Kpz.ThermalState.Block
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a j k l e o r m s p L x y z : ℕ} [NeZero d] {S : Cartesian (One d)} {b u : ℝ}
  {η : Bond d} {γ : Type} [Fintype γ] [DecidableEq γ]

lemma amplify_pad (h : o+k ≤ n) (X : Joint (SymIdx 2 s) d k) :
    amplify (SymIdx 2 s) (Experiment.padStar h 0) X = pad n o X := rfl

namespace Pattern
variable {P : Pattern S γ}

variable (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) (hR : Ready L (P.size L) b p s)

/-- The unitary windows in a chain. -/
def Passes.units (n : ℕ) : (P.family n).Intervals (P.inside n) L (P.size L) p s :=
  (h.tested hw n).intervals (P.windows n L) hR

lemma Passes.units_shift (ho : o+k ≤ n) (hx : x ≤ y) (hy : y ≤ k) (hu : |u| ≤ 1/2) :
    ((h.units hw hR n).realRows hu (o+x) (o+y) : Joint (SymIdx 2 s) d n) =
      pad n o ((h.units hw hR k).realRows hu x y : Joint (SymIdx 2 s) d k) :=
  ((P.matching ho hx hy).value (h.tested hw k) (h.tested hw n) (P.windows k L) (P.windows n L)
    hR hx (by omega) (by omega) (by simpa using hu)).trans (amplify_pad ho _)

/-- The steps of a row in a chain. -/
def Passes.steps (hu : |u| ≤ 1/2) (e n : ℕ) : Steps (Joint (SymIdx 2 s) d n) :=
  Window.truncate ((h.units hw hR n).realRows hu) e

theorem Passes.compatible (hu : |u| ≤ 1/2) (e : ℕ) : Compatible (h.steps hw hR hu e) where
  shift {n k o x y} ho hx hy := by
    have h₁ := h.units_shift hw hR (o:=o) (k:=k) (n:=n) (x:=max x (y-e)) (y:=y+1) ho
      (by omega) (by omega) hu
    have h₂ := h.units_shift hw hR (o:=o) (k:=k) (n:=n) (x:=max x (y-e)) (y:=y) ho
      (by omega) (by omega) hu
    have hm : max (o+x) (o+y-e) = o + max x (y-e) := by omega
    have hs (X : Joint (SymIdx 2 s) d k) : pad n o (star X) = star (pad n o X) :=
      map_star (amplify (SymIdx 2 s) (Experiment.padStar ho 0)) X
    change ((h.units hw hR n).realRows hu (max (o+x) (o+y-e)) (o+y+1) : Joint (SymIdx 2 s) d n) *
      star ((h.units hw hR n).realRows hu (max (o+x) (o+y-e)) (o+y) : Joint (SymIdx 2 s) d n) = _
    rw [hm,Nat.add_assoc o y 1,h₁,h₂,← hs]
    exact (map_mul (amplify (SymIdx 2 s) (Experiment.padStar ho 0)) _ _).symm

section Conditions

variable (e : ℕ)

lemma Passes.conserves (hu : |u| ≤ 1/2) (n : ℕ) (i : Fin 3) :
    ConservesAt ((h.units hw hR n).realRows hu) (auxHom (SymIdx 2 s) (Cfg d n) (Symmetric.spin s i))
      (fun x => siteHom (SymIdx 2 s) (Cfg d n) (spinAt S n x i)) where
  total l k _ := by
    have he := (h.units hw hR n).rotates (h.tested hw n) l k (x:=(u:ℂ)) (by simpa using hu) i
    rw [combinedSpin,Cartesian.Q,Finset.sum_apply,map_sum] at he
    exact he.symm
  exterior l k _ x hx := by
    have ha := spin_away (F:=P.family n) (A:=P.inside n) (l:=l) (j:=k) (i:=x) hx i
    exact ((h.units hw hR n).passive (h.tested hw n) ha (x:=(u:ℂ)) (by simpa using hu)).symm

lemma Passes.outside (hu : |u| ≤ 1/2) (n : ℕ) (i : Fin n)
    (hi : i.val < l ∨ k ≤ i.val) (a c : Fin d) :
    Commute (Window.row (h.steps hw hR hu e n) l k : Joint (SymIdx 2 s) d n)
      (siteHom (SymIdx 2 s) (Cfg d n) ((siteMU i).E a c)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by have := i.isLt; omega⟩
  have hv (x y : ℕ) (hx : l ≤ x) (hy : y ≤ k) :
      Commute ((h.units hw hR (m+1)).realRows hu x y : Joint (SymIdx 2 s) d (m+1))
        (siteHom (SymIdx 2 s) (Cfg d (m+1)) ((siteMU i).E a c)) :=
    ((h.units hw hR (m+1)).passive (h.tested hw (m+1))
      ((P.realSpins m).away i (l:=x) (j:=y) (by omega) a c) (x:=(u:ℂ)) (by simpa using hu)).symm
  refine product_commute fun j hj hj' => ?_
  change Commute (((h.units hw hR (m+1)).realRows hu (max l (j-e)) (j+1) : _) *
    (((h.units hw hR (m+1)).realRows hu (max l (j-e)) j)⁻¹ :
      unitary (Joint (SymIdx 2 s) d (m+1))).val) _
  exact (hv _ _ (le_max_left _ _) (by omega)).mul_left
    (inverse_commute (hv _ _ (le_max_left _ _) (by omega)))

/-- The rows satisfy the locality and symmetry conditions, with small edges. -/
theorem Passes.strip (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hs : 4 ≤ s) (hp : 0 < p) (he : 0 < e)
    (hl : 2*p*r ≤ e) (hL : 2*e+1 ≤ L) (n : ℕ) :
    Strip (h.steps hw hR hu e n) S e (Family.joinCost L p e (P.size L) / s) where
  memory := local_truncate _ e
  support l k _ i hi a c := by
    rw [SU_E]
    exact (h.outside hw hR e hu n i hi a c).eq
  total l k hlk _ i := by
    have ht := ((h.conserves hw hR hu n i).truncated e).total l k hlk
    have hq : totalSpin S n s l k i = auxHom (SymIdx 2 s) (Cfg d n) (Symmetric.spin s i) +
        ∑ x ∈ Finset.Ico l k, siteHom (SymIdx 2 s) (Cfg d n) (spinAt S n x i) :=
      congrArg (auxHom (SymIdx 2 s) (Cfg d n) (Symmetric.spin s i) + ·)
        (map_sum (siteHom (SymIdx 2 s) (Cfg d n)) (fun x => spinAt S n x i) (Finset.Ico l k))
    rw [hq]
    exact ht
  near k hk hk' := by
    change ‖(CellWord.edge (Window.truncate ((h.units hw hR n).realRows hu) e) e k : Joint (SymIdx 2 s) d n) - 1‖ ≤ _
    rw [CellWord.inverse_edge]
    exact (h.units hw hR n).join_bound (h.tested hw n) (P.windows n L) hR hs hp he hl hL hu ha
      (by omega) le_rfl

theorem Passes.sweeps (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hs : 4 ≤ s) (hp : 0 < p) (he : 0 < e)
    (hl : 2*p*r ≤ e) (hL : 2*e+1 ≤ L) :
    Sweeps (h.steps hw hR hu e) S e (Family.joinCost L p e (P.size L) / s) where
  toCompatible := h.compatible hw hR hu e
  strip := h.strip hw hR e hu ha hs hp he hl hL
  spin := P.spin
  small := div_nonneg (Family.joinCost_nonneg ..) (Nat.cast_nonneg _)

end Conditions
end Pattern
end Kpz.ThermalTransport.FiniteRow
