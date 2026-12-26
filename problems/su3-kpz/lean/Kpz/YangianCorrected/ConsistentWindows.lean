import Kpz.YangianCorrected.UnitaryWindows

/-!
# Consistent unitary rows from finite local tests

A memory length of `2*p*r` is enough to restrict each step to
a window at order `s⁻ᵖ`. The same constants apply to all locations
and all finite chains meeting the local size bounds.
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
variable [Nonempty α] {b : ℝ} {j : ℕ}

open Window

def cost (L p : ℕ) (K : ℝ) :=
  let D := budget L K
  8 + 480 * (p:ℝ) + 40 * Real.exp (4*D) * (Real.exp (4*D)^2 + 1)

lemma cost_nonneg (L p : ℕ) (K : ℝ) : 0 ≤ cost L p K := by
  unfold cost
  positivity

variable [DecidableEq ι] {d : ℕ} {u : ℝ}

/-- The last step of an interval matrix depends only on the last sites, for all intervals of bounded length. -/
theorem Intervals.difference (U : F.Intervals t L K p s)
    (h : F.Tested t r) (hw : F.Windows t L K) (hR : Ready L K b p s)
    (hd : 0 < d) (hl : 2*p*r ≤ d) (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2)
    {l j : ℕ} (hlj : l+d ≤ j) (hL : j+1-l ≤ L) :
    ‖(quotient (U.realRows hu) l j : PairM (SymIdx 2 s) α)-quotient (U.realRows hu) (j-d) j‖ ≤ cost L p K / (s:ℝ)^p := by
  let X := U.realRows hu
  let V := fun i => F.model t p s i (j+1) u * Ring.inverse (F.model t p s i j u)
  have ha' : |u| < b := by linarith [hR.positive]
  have h₁ := U.change h hw hR hu ha' (m:=l) (j:=j) (by omega) (by omega)
  have h₂ := U.change h hw hR hu ha' (m:=j-d) (j:=j) (by omega) (by omega)
  have h₃ := h.shorten hw hR (l:=l) (m:=j-d) (j:=j) (z:=u)
    (by omega) (by omega) (by omega) (by simpa using ha)
  rw [norm_sub_rev] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V l) _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (V (j-d)) _).trans
      (add_le_add h₃ h₂))).trans_eq ?_)
  unfold cost Kpz.Yangian.Corrected.Symmetric.error
  ring

theorem Intervals.consistent (U : F.Intervals t L K p s)
    (h : F.Tested t r) (hw : F.Windows t L K) (hR : Ready L K b p s)
    (hd : 0 < d) (hl : 2*p*r ≤ d) (hL : 2*d+1 ≤ L)
    (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) :
    Consistent (U.realRows hu) d (cost L p K / (s:ℝ)^p) where
  empty := U.empty hu
  difference _ _ hlj hj := U.difference h hw hR hd hl hu ha hlj (by omega)

/-- The rows with a bounded memory are close to the interval matrices on all intervals of bounded length. -/
theorem Intervals.approx (U : F.Intervals t L K p s)
    (h : F.Tested t r) (hw : F.Windows t L K) (hR : Ready L K b p s)
    (hd : 0 < d) (hl : 2*p*r ≤ d) (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2)
    {l n : ℕ} (hln : l ≤ n) (hL : n-l ≤ L) :
    ‖(Window.row (truncate (U.realRows hu) d) l n : PairM (SymIdx 2 s) α)-U.realRows hu l n‖ ≤ ((n-l:ℕ):ℝ)*(cost L p K / (s:ℝ)^p) := by
  refine truncate_approx (U.empty hu) hln fun j hj hj' => ?_
  rw [truncate]
  rcases le_total (l+d) j with he|he
  · rw [max_eq_right (by omega : l ≤ j-d),norm_sub_rev]
    exact U.difference h hw hR hd hl hu ha he (by omega)
  · rw [max_eq_left (by omega : j-d ≤ l),sub_self,norm_zero]
    exact div_nonneg (cost_nonneg L p K) (by positivity)

open Filter

theorem localized (L p : ℕ) (K : ℝ) (hp : 0 < p) :
    ∃ B C : ℝ, 0 < B ∧ B ≤ 1/2 ∧ 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop,
      ∀ {ι α : Type} [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
        (F : Family ι (Mat α)) (t : Finset ι) (r d : ℕ),
      0 < d → 2*p*r ≤ d → 2*d+1 ≤ L → F.Tested t r → F.Windows t L K →
        ∃ U : F.Intervals t L K p s, ∀ u : ℝ, ∀ hu : |u| ≤ 1/2, |u| ≤ B →
          Consistent (U.realRows hu) d (C / (s:ℝ)^p) := by
  obtain ⟨b,hb,hs⟩ := eventually_ready L K
  refine ⟨min (b/2) (1/2),cost L p K,by positivity,min_le_right ..,cost_nonneg ..,?_⟩
  filter_upwards [hs p hp] with s hR
  intro ι α _ _ _ _ F t r d hd hl hL h hw
  exact ⟨h.intervals hw hR,fun _ _ hu =>
    Intervals.consistent _ h hw hR hd hl hL _ (hu.trans (min_le_left ..))⟩

end Cartesian.Family
end Kpz.Yangian.Corrected
