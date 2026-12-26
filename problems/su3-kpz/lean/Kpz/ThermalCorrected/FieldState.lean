import Kpz.ThermalCorrected.FieldEnds
import Kpz.ThermalCorrected.WordSpin
import Kpz.ThermalCorrected.RowAverage

/-!
# The state in which to estimate a word of rows

One can use the physical Gibbs operator, or the product of one-site
field weights. In the latter case each physical current commutes with
the field sum, so imaginary-time averaging leaves the current unchanged.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing




open Kpz.ThermalState.Block Kpz.Yangian.Corrected.Cartesian

variable {d n : ℕ} [NeZero d] {q ψ : One d} {η ξ : Bond d} {field : Option (One d)}
    {β μ ν : ℝ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

inductive StaticChoice (η : Bond d) (q : One d) (μ : ℝ) :
    Bond d → ℝ → ℝ → Option (One d) → Prop
  | thermal (β : ℝ) : StaticChoice η q μ η β μ none
  | product {ψ : One d} (hp : ψᴴ = ψ) (hc : η.Conserves ψ) (hs : Commute ψ q)
      {ν : ℝ} (hb : ‖ψ‖ ≤ ν) :
      StaticChoice η q μ (fieldBond (show (-ψ)ᴴ = -ψ by rw [conjTranspose_neg,hp])) 1 ν (some ψ)

/-- The physical inverse temperature vanishes in the product case. -/
def physicalBeta (field : Option (One d)) (β : ℝ) := if field.isSome then 0 else β

def initialTerm (field : Option (One d)) (X : Joint α d (n+1)) :=
  if field.isSome then 0 else X

def equilibrium (η : Bond d) (field : Option (One d)) (X : Joint α d (n+1)) :=
  match field with
  | none => free η α n + X
  | some ψ => fieldMatrix η ψ α n

lemma field_full (hp : (-ψ)ᴴ = -ψ) (η : Bond d) (n : ℕ) :
    cutEnergy (fieldBond hp) α (siteHom α _ (loc (Fin.last n) (-ψ))) =
      fieldMatrix η ψ α n := by
  rw [cutEnergy,← map_add,fieldMatrix,fieldEnergy,zero_smul,zero_sub]
  congr 1
  have h := field_before hp (Nat.succ_pos n) (le_refl (n+1))
  rw [energyBefore,show (univ.filter fun b : Fin n => b.val+1 < n+1) = univ by
    ext j; simp,FiniteRow.siteOp,dite_eq_left (by omega)] at h
  simp only [ite_eq_left (Fin.isLt _),loc_neg,sum_neg_distrib] at h
  rw [loc_neg]
  exact h

omit [Nonempty α] in
lemma field_average (hc : η.Conserves ψ) (hs : Commute ψ q) (i : ℕ → Fin (edges n))
    (k : ℝ) (N : ℕ) :
    imagAverage (fieldMatrix η ψ α (edges n)) 1 (plane k N (indexOp α (density η q) i)) =
      plane k N (indexOp α (density η q) i) := by
  have h₀ : Commute (sumSpin ψ 2) η.h := by
    rw [sumSpin,Fin.sum_univ_two]
    exact (show Commute η.h (loc 0 ψ + loc 1 ψ) from hc).symm
  have h₁ := (site_total hs.symm (1:Fin 2)).symm
  have h₂ : Commute (sumSpin ψ 2) (η.jcur2 q) :=
    ((h₀.mul_right h₁).sub_right (h₁.mul_right h₀)).smul_right _
  have h₃ : Commute (fieldMatrix η ψ α (edges n)) (plane k N (indexOp α (density η q) i)) := by
    refine Commute.sum_right _ _ _ fun x _ => Commute.smul_right ?_ _
    apply Commute.symm
    apply fieldMatrix_comm_of_total
    rw [indexOp,Kpz.Yangian.place_apply,density_eq]
    apply Commute.map
    have hi : (i x).val + 2 ≤ edges n + 1 := by omega
    symm
    rw [commute_iff_eq,← sub_eq_zero,← ad_apply,Kpz.Yangian.Range.sumSpin_ad hi,
      ad_eq_zero h₂.eq,map_zero]
  simp [imagAverage_apply,imaginary_of_commute _ _ _ h₃]

end Kpz.ThermalCorrected
