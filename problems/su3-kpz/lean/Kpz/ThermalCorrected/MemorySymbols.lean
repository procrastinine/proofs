import Kpz.ThermalCorrected.SpinBracket
import Kpz.YangianCorrected.MemorySeries

/-!
# The first two logarithmic coefficients of a long row

Every site contributes its full spin. An ordered pair whose earlier
site is outside the memory returns in the commutator of successive
logarithms. Local corrections return only when fully contained
in the memory at their last site.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Complex PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι α : Type} [Fintype α] [DecidableEq α]
    {F : Cartesian.Family ι (Mat α)} {t : Finset ι} {r m l n s p L : ℕ}
open Cartesian Conjugation

lemma symbols_local (h : F.Tested t r) (hs : 0 < s) (hm : m ≤ n) :
    Symbols s (F.localSeries t s m n) (Q F.S m n) (F.corrected t m n) := by
  rw [Family.localSeries]
  rcases hm.eq_or_lt with rfl|hm
  · rw [F.corrected_empty,Q,Finset.Ico_self,Finset.sum_empty,ite_eq_right (lt_irrefl _)]
    exact Symbols.one s
  rw [ite_eq_left hm]
  obtain ⟨h₀,h₁,h₂⟩ := h.symbols hm.le hs
  exact ⟨h₀,h₁,h₂⟩

lemma q_join (F : Family ι (Mat α)) (hl : l ≤ m) (hm : m ≤ n) :
    Q F.S l n = Q F.S l m + Q F.S m n :=
  (Finset.sum_Ico_consecutive F.S hl hm).symm

lemma q_step (F : Family ι (Mat α)) (hl : l ≤ n) :
    Q F.S l (n+1) = Q F.S l n + F.S n := Finset.sum_Ico_succ_top hl F.S

theorem symbols_long (h : F.Tested t r) (hs : 0 < s)
    (o : ℕ → ℕ) (hl : l ≤ n) :
    Symbols s (F.seriesAt t s o l n) (Q F.S l n) (F.corrected (F.retained t o) l n) := by
  induction n,hl using Nat.le_induction with
  | base =>
    rw [F.series_empty,F.corrected_empty,Q,Finset.Ico_self,Finset.sum_empty]
    exact Symbols.one s
  | succ n hl ih =>
    let m := max l (n-o n)
    have h₀ : l ≤ m := le_max_left ..
    have h₁ : m ≤ n := by unfold m;omega
    have hu := symbols_local h hs h₁
    have hv := symbols_local h hs (show m ≤ n+1 by omega)
    rw [q_step F h₁,F.corrected_step t h₁] at hv
    rw [q_join F h₀ h₁] at ih
    rw [F.series_step _ _ _ hl,q_step F hl,F.corrected_step (F.retained t o) hl,
      F.retained_added,q_join F h₀ h₁]
    exact hu.step hv ih (h.reflect hs _ _) (F.q_commute l h₁)

theorem symbols_full (h : F.Tested t r) (hs : 0 < s)
    {d : ℕ} (hd : r ≤ d+1) (hl : l ≤ n) :
    Symbols s (F.seriesAt t s (fun _ => d) l n) (Q F.S l n) (F.corrected t l n) := by
  simpa only [Family.retained_all h hd] using symbols_long h hs (fun _ => d) hl

end Kpz.ThermalTransport.FiniteRow.SpinMoment

