import Kpz.YangianCorrected.MarkedTrial

/-!
# Locality of each end shift

At a severed cut the untouched side cancels from the quotient. The
same accuracy holds for all shifts in the closed unit disc.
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

variable [Nonempty α] {b : ℝ} {x z : ℂ}
open Ring

theorem Tested.terminal_shift (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hx : ‖x‖ ≤ b/2)
    (hi : F.hi i ≤ F.lo i + 1) (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hl : l ≤ m) (hm : m+2*p*r ≤ F.lo i) (hn : F.lo i < n) (hL : n-l ≤ L) :
    ‖F.moved t p s l n x i c z * inverse (F.model t p s l n x) -
      F.moved t p s m n x i c z * inverse (F.model t p s m n x)‖
      ≤ (8 + 480 * p) / (s:ℝ)^p := by
  let j := F.lo i
  have hl' : l ≤ n := by omega
  have hm' : m ≤ n := by omega
  rw [← h.insert_value hw hR hl' hL j i hs hc hz,
    ← h.trial_physical hw hR hl' hL j,
    ← h.insert_value hw hR hm' (by omega) j i hs hc hz,
    ← h.trial_physical hw hR hm' (by omega) j]
  refine Trial.shorter hR.positive hR.size univ (by simp) hx ?_ (fun _ => by simp)
  intro v _ a _ hv
  let k := cutAt r j a
  have hmk : m ≤ k := le_trans (by unfold j; omega : m ≤ j-2*p*r) (cuts_between a).1
  have hlk := hl.trans hmk
  have hkj : k ≤ F.lo i := (cuts_between a).2
  have hkn := hkj.trans hn.le
  refine ⟨h.insert_trial hw hR hkn (by omega) j i hs hc hz,h.trial hw hR hkn (by omega) j,
    h.trial hw hR hlk (by omega) j,h.trial hw hR hmk (by omega) j,?_⟩
  have hnone (d : ℕ) : i ∉ F.active t d k := by
    intro hy
    have hz := (mem_filter.mp hy).2.2
    have hc := F.support i
    omega
  have he (d : ℕ) (hd : d ≤ k) := h.cut hd hkn (by omega : 0 < s)
    (h.insert_crossing (j:=j) hi c z a v hv)
  simp only [insert_series,trial_series]
  have hu := h.crossing (j:=j) a v hv
  exact ⟨by rw [he l hlk,F.stepSeries_unchanged t (hnone l)], h.cut hlk hkn (by omega) hu,
    by rw [he m hmk,F.stepSeries_unchanged t (hnone m)], h.cut hmk hkn (by omega) hu⟩

theorem Tested.initial_shift (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hx : ‖x‖ ≤ b/2)
    (hi : F.hi i ≤ F.lo i + 1) (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hl : l ≤ F.lo i) (hm : F.hi i + 2*p*r ≤ m) (hn : m ≤ n) (hL : n-l ≤ L) :
    ‖inverse (F.model t p s l n x) * F.moved t p s l n x i c z -
      inverse (F.model t p s l m x) * F.moved t p s l m x i c z‖
      ≤ (8 + 480 * p) / (s:ℝ)^p := by
  have hp := F.support i
  have hl' : l ≤ n := by omega
  have hm' : l ≤ m := by omega
  rw [← h.insert_value hw hR hl' hL m i hs hc hz,
    ← h.trial_physical hw hR hl' hL m,
    ← h.insert_value hw hR hm' (by omega) m i hs hc hz,
    ← h.trial_physical hw hR hm' (by omega) m]
  refine Trial.shorter_left hR.positive hR.size univ (by simp) hx ?_ (fun _ => by simp)
  intro v _ a _ hv
  let k := cutAt r m a
  have hik : F.hi i ≤ k := le_trans (by omega : F.hi i ≤ m-2*p*r) (cuts_between a).1
  have hlk : l ≤ k := by omega
  have hkm : k ≤ m := (cuts_between a).2
  have hkn := hkm.trans hn
  refine ⟨h.insert_trial hw hR hlk (by omega) m i hs hc hz,h.trial hw hR hlk (by omega) m,
    h.trial hw hR hkn (by omega) m,h.trial hw hR hkm (by omega) m,?_⟩
  have hnone (d : ℕ) : i ∉ F.active t k d := by
    intro hy
    have hy' := (mem_filter.mp hy).2.1
    omega
  have he (d : ℕ) (hd : k ≤ d) := h.cut hlk hd (by omega : 0 < s)
    (h.insert_crossing (j:=m) hi c z a v hv)
  simp only [insert_series,trial_series]
  have hu := h.crossing (j:=m) a v hv
  exact ⟨by rw [he n hkn,F.stepSeries_unchanged t (hnone n)], h.cut hlk hkn (by omega) hu,
    by rw [he m hkm,F.stepSeries_unchanged t (hnone m)], h.cut hlk hkm (by omega) hu⟩

end Cartesian.Family
end Kpz.Yangian.Corrected

