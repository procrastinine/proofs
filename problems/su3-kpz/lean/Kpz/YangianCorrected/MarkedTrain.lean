import Kpz.YangianCorrected.MarkedPlacement

/-!
# Short train estimates from the boundary equation

The same error budget controls the step quotients and the train
identity on every interval large enough to contain its end windows.
The two end interactions are Hermitian.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric Fundamental
variable [DecidableEq ι] {i : ι} {c : ℂ} {j : ℕ}

open Window Complex
variable {x : ℂ} {u b D : ℝ} {w d : ℕ} {H : Mat α} {o : ι}

def trainPrice (L p : ℕ) (K D : ℝ) :=
  cost L p K +
    2 * Real.exp (4 * budget L K) * (Real.exp (4 * budget L K)^2 + 1) *
    (2*D + 4*variationCost L K) + 2 * (8 + 480 * p)

lemma price_le (L p : ℕ) (K : ℝ) (hd : 0 ≤ D) : cost L p K ≤ trainPrice L p K D := by
  have hv := variationCost_nonneg L K
  unfold trainPrice
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

variable [Nonempty α]

theorem Placed.train (a : F.Placed t m n H i o) (U : F.Intervals t L K p s)
    (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hx : |u| ≤ b/2)
    (ht : 2*p*r+1 ≤ w) (hw' : m+w ≤ n) (hL : n-m ≤ L) (hD : ‖H‖ ≤ D) :
    let T := siteHom (SymIdx 2 s) α H
    let V := U.value m n u
    ‖V * (T + F.entrance t p s w m u i) - (T + F.exitTerm t p s w n u o) * V‖ ≤
      trainPrice L p K D / (s:ℝ)^p := by
  have hx' : ‖(u:ℂ)‖ ≤ b/2 := by simpa using hx
  have hx₀ : ‖(u:ℂ)‖ < b := by linarith [hR.positive]
  have hu : |u| ≤ 1/2 := by linarith [hR.small]
  have hm : m < n := by omega
  have hi := (near_inverse (h.model_near hw hR hm.le hL hx₀)).1
  have hv : star (siteHom (SymIdx 2 s) α H) = siteHom _ _ H := by
    rw [star_siteHom,a.selfadjoint]
  have he := a.locality h hw hR hs hx' ht hw' hL
  have hf := a.toEndEquation.train hi
  dsimp only at hf
  rw [sub_eq_add_neg] at hf
  have hz := h.full_cost hw hR hs hx₀ hm.le hL hD (i:=i) (o:=o)
  have hc := (U.valid m n hm hL).close u (by simpa using hu)
  refine (approximate_train (U.realRows hu m n) hv hf hc he.1 he.2 hz).trans ?_
  have hcost : 0 ≤ cost L p K / (s:ℝ)^p := div_nonneg (cost_nonneg ..) (by positivity)
  refine le_trans (le_add_of_nonneg_left hcost) ?_
  unfold trainPrice Symmetric.error
  exact le_of_eq (by ring)

end Cartesian.Family
end Kpz.Yangian.Corrected

