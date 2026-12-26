import Kpz.ModeExclusion.ScalarGradient
import Kpz.Singlet.BondComm

/-!
# The energy current and the derivative of a scalar difference

The row equation on a bond determines the evolution of differences
of scalar insertions. Both sides are defined in the tracial Hilbert
space, so differentiating a nonlocal observable is unnecessary.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
open Kpz.Rows.Finite Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
variable {L j : ℕ} (b : ℤ)
open scoped Kronecker

open Kpz.Singlet (adB adB_eq_Kb adB_eq_zero Kfun_eq_sum_adB)

/-- Current into the bond starting at site `x`. -/
def eFlux (d : ℕ) [NeZero d] (x : ℤ) : Hs d :=
  Complex.I • adB (swapBond d) (x-1) (energy d x)

lemma energy_in (j : ℕ) (hj : j+2 ≤ L) :
    energy d (b+j) = emb b L ((swapBond d).bondF b L (b+j)) := by
  rw [Gate.bondF_eq_padL _ b hj,emb_padL hj];rfl

lemma energy_ad_in {x y : ℤ} (hx : b ≤ x) (hx' : x+1 < b+L)
    (hy : b ≤ y) (hy' : y+1 < b+L) :
    adB (swapBond d) x (energy d y) =
      emb b L ⁅(swapBond d).bondF b L x,(swapBond d).bondF b L y⁆ := by
  have hy₀ : energy d y = emb b L ((swapBond d).bondF b L y) := by
    simpa only [show b + ((y-b).toNat:ℤ) = y by omega]
      using energy_in (d:=d) b (y-b).toNat (L:=L) (by omega)
  rw [hy₀,adB_eq_Kb _ (emb_mem _ _) ⟨hx,hx'⟩,Bond.Kb,toMat_emb,Ring.lie_def]

lemma flux_in (j : ℕ) (hj : j+3 ≤ L) :
    eFlux d (b+j+1) =
      emb b L (Complex.I • ⁅(swapBond d).bondF b L (b+j),(swapBond d).bondF b L (b+j+1)⁆) := by
  rw [eFlux,add_sub_cancel_right,energy_ad_in b (L:=L) (by omega) (by omega)
    (by omega) (by omega),emb_smul]

lemma energy_derivative (d : ℕ) [NeZero d] (x : ℤ) :
    Complex.I • (swapBond d).Kfun (energy d x) = eFlux d x - eFlux d (x+1) := by
  have hm : energy d x ∈ HL (Iv x 2) := emb_mem x _
  have hI : Finset.Ico (x-1) (x+((2:ℕ):ℤ)+1) = {x-1,x,x+1,x+2} := by
    ext i
    simp only [mem_Ico,mem_insert,mem_singleton]
    omega
  have h₀ : adB (swapBond d) x (energy d x) = 0 := by
    rw [energy_ad_in x (L:=2) le_rfl (by omega) le_rfl (by omega),Ring.lie_def,emb_sub,sub_self]
  have h₂ : adB (swapBond d) (x+2) (energy d x) = 0 := by
    apply adB_eq_zero _ hm <;> simp only [Iv,Set.mem_ofPred_eq] <;> omega
  have h₁ : adB (swapBond d) (x+1) (energy d x) = -adB (swapBond d) x (energy d (x+1)) := by
    rw [energy_ad_in x (L:=3) (by omega) (by omega) le_rfl (by omega),
      energy_ad_in x (L:=3) le_rfl (by omega) (by omega) (by omega),Ring.lie_def,Ring.lie_def,emb_sub,emb_sub,neg_sub]
  rw [Kfun_eq_sum_adB _ hm,hI,sum_insert,sum_insert,sum_insert,sum_singleton,h₀,h₂,h₁,
    zero_add,add_zero,←sub_eq_add_neg,smul_sub,eFlux,eFlux,add_sub_cancel_right]
  all_goals simp only [mem_insert,mem_singleton];omega

lemma hasDerivAt_energy (d : ℕ) [NeZero d] (x : ℤ) (t : ℝ) :
    HasDerivAt (fun r => (swapBond d).U r (energy d x))
      ((swapBond d).U t (eFlux d x - eFlux d (x+1))) t := by
  rw [←energy_derivative]
  exact (swapBond d).hasDerivAt_U
    (⟨energy d x,mem_Loc_of_mem (emb_mem x (swapBond d).h)⟩ : Loc d) t

def change (G : Gate ι d) (x : ℤ) := G.Trow (eFlux d x) - eFlux d x

theorem hasDerivAt_scalar (hP : S.h = swapM) (u : ℝ) (x : ℤ) (t : ℝ) :
    let G := R.realGate S hS ha.le ha₁ u
    let V := increment hS R ha₁ ha u
    HasDerivAt (fun r => (swapBond d).U r ((2:ℂ) • (V x - V (x+1))))
      ((swapBond d).U t (change G x - change G (x+1))) t := by
  intro G V
  have hd := hasDerivAt_energy d x t
  have h := ((G.Trow.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd).sub hd
  change HasDerivAt (fun r => G.Trow ((swapBond d).U r (energy d x)) - (swapBond d).U r (energy d x))
    (G.Trow ((swapBond d).U t (eFlux d x - eFlux d (x+1))) -
      (swapBond d).U t (eFlux d x - eFlux d (x+1))) t at h
  have hs := G.Trow_U (swapBond d) (realGate_sutherland R hS hP ha.le ha₁ u).telescopes
  have e : G.Trow (energy d x) - energy d x = (2:ℂ) • (V x - V (x+1)) :=
    scalar_gradient hS R ha₁ ha hP u x
  simp only [hs,←map_sub,e] at h
  convert h using 1
  simp only [map_sub,change]
  abel

end Kpz.ModeExclusion.Microscopic
