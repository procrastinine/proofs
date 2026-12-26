import Kpz.Ballistic.GibbsDeficit

/-!
# The highest field eigenvalue

We need a single notion of the highest field value, independent of
which second charge was used to resolve the joint eigenspaces.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

namespace Gaps

variable {α : Type} [Fintype α] [DecidableEq α] {H K X : Mat α}
    {J : Type} [Fintype J] (R : Resolution (two H K) J)

def peak (H : Mat α) := sSup {a : ℝ | ∃ X : Mat α, X ≠ 0 ∧ H * X = (a:ℂ) • X}

lemma hit {β : Type} {Y : Matrix α β ℂ} (hy : Y ≠ 0) : ∃ i, R.P i * Y ≠ 0 := by
  by_contra! hh
  apply hy
  rw [← Matrix.one_mul Y,← R.total,Matrix.sum_mul]
  exact sum_eq_zero fun i _ => hh i

lemma peak_eq (i : J) (hi : ∀ j, R.value j false ≤ R.value i false) :
    peak H = R.value i false := by
  unfold peak
  apply IsGreatest.csSup_eq
  refine ⟨⟨R.P i,(R.block i).nonzero,R.eigen i false⟩,?_⟩
  rintro a ⟨Y,hy,he⟩
  obtain ⟨j,hj⟩ := hit R hy
  rw [← identify R j false he hj]
  exact hi j

variable [Nonempty α]

lemma at_peak : ∃ i, R.value i false = peak H := by
  obtain ⟨i,hi⟩ := maximum R
  exact ⟨i,(peak_eq R i hi).symm⟩

lemma le_peak (j : J) : R.value j false ≤ peak H := by
  obtain ⟨i,hi⟩ := maximum R
  rw [peak_eq R i hi]
  exact hi j

lemma peak_le (h : Hᴴ = H) {a : ℝ}
    (ha : ∀ X : Mat α, X ≠ 0 → ∀ b : ℝ, H * X = (b:ℂ) • X → b ≤ a) :
    peak H ≤ a := by
  obtain ⟨J,_,⟨S⟩⟩ := resolve_two h h (Commute.refl _)
  obtain ⟨j,hj⟩ := at_peak S
  rw [← hj]
  exact ha _ (S.block j).nonzero _ (S.eigen j false)

lemma peak_lower {β : Type} (h : Hᴴ = H) {a : ℝ} {Y : Matrix α β ℂ} (hy : Y ≠ 0)
    (he : H * Y = (a:ℂ) • Y) : a ≤ peak H := by
  obtain ⟨J,_,⟨S⟩⟩ := resolve_two h h (Commute.refl _)
  obtain ⟨j,hj⟩ := hit S hy
  rw [← identify S j false he hj]
  exact le_peak S j

lemma peak_mean (h : Hᴴ = H) :
    peak H - (gibbs (-H) 1 H).re ≤ error (Fintype.card α) := by
  obtain ⟨J,_,⟨S⟩⟩ := resolve_two h h (Commute.refl _)
  obtain ⟨i,hi⟩ := maximum S
  rw [peak_eq S i hi]
  exact near_top S i hi

lemma mean_le_peak (h : Hᴴ = H) : (gibbs (-H) 1 H).re ≤ peak H := by
  obtain ⟨J,_,⟨S⟩⟩ := resolve_two h h (Commute.refl _)
  rw [prob_eval (X:=H) S (fun j => S.value j false) (fun j => S.eigen j false)]
  calc
    _ ≤ ∑ j, peak H * prob S j := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (le_peak S j) (prob_pos S j).le
    _ = _ := by rw [← Finset.mul_sum,prob_total,mul_one]

end Gaps

end Kpz.Ballistic
