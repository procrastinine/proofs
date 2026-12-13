module

public import Squeezing.RadiusJoint
public import Squeezing.RadiusLattice
public import Squeezing.RadiusPaths

@[expose] public section

/-!
# Order and squeezing for the same translated cube profiles
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Filter MixedNoise
open scoped Topology

namespace Lattice
variable {D a r w : ℕ}

def steps (a r i : ℕ) := 3*(i+2)^(a-r)

def comparisonCost (D a r i : ℕ) : ℝ := 40*(steps a r i:ℝ)^2*3^D

theorem comparisons (D : ℕ) (hr0 : 0 < r) (hr : r ≤ a) (i : ℕ)
    (v : Space (size D a i)) :
    expval (deficit (size D a i)) v ≤ comparisonCost D a r i * singletCost (bonds D a r i) v := by
  have hm : 2 ≤ (i+2)^r := (show 2 ≤ i+2 by omega).trans (Nat.le_self_pow hr0.ne' _)
  refine cube_paths (label D a i) (by unfold size; positivity)
    (b:=((i+2)^r)/2) (by omega) (by omega) (by omega)
    (Nat.pow_le_pow_right (by omega) hr) (by unfold steps; positivity) ?_ _
  rw [steps,mul_assoc,mul_left_comm]
  conv_lhs => rw [←Nat.sub_add_cancel hr,pow_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem comparison (hr0 : 0 < r) (hr : r ≤ a) (hs : 2*(a-r) < D*r) :
    Comparison (averages D a r) (bound D r) (comparisonCost D a r) := by
  refine ⟨Eventually.of_forall (fun i =>
    ⟨by unfold comparisonCost; positivity, comparisons D hr0 hr i⟩),?_⟩
  have he := (subextensive hs).const_mul (360*3^D)
  rw [mul_zero] at he
  apply he.congr
  intro i
  rw [comparisonCost,bound,base,steps,Nat.mul_comm 2 (a-r),pow_mul,pow_mul]
  push_cast
  ring

/-- A single class of finite-range profiles has near-saturation in the
Gibbs state matching the product energy and a vanishing transverse cost
under unitary dynamics from that product. -/
theorem correspondence (hd : 0 < D) (hw : 0 < w) (hr : r ≤ a) (hs : a + 3*w < 2*r)
    (hc : 2*(a-r) < D*r) (hΔ : Δ < 1) :
    (∃ β, Matched (fun i => H (bonds D a r i) Δ) β ∧
      Saturated (fun i => H (bonds D a r i) Δ) β) ∧
    Vanishing (fun i => GraphCost.quench (H (bonds D a r i) Δ) (clock D w i)) ∧
    Tendsto (fun i => clock D w i ^ 2 *
      Mixed.cost (GraphCost.quench (H (bonds D a r i) Δ) (clock D w i)))
      atTop (𝓝 (4/(1-Δ)^2)) := by
  have h := run hd hw hr hs hΔ
  obtain ⟨β,hβ⟩ := h.matched
  exact ⟨⟨β,hβ,h.saturation (comparison (by omega) hr hc) hβ⟩,h.law⟩

end Lattice

end Squeezing.Radius
