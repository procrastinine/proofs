import Kpz.YangianCorrected.UniformTrials

/-!
# Error on replacing a full step by a short step

For any two left endpoints, the last `2*p*r` sites contain the
required number of independent cuts. The estimate is uniform in
the physical Hilbert space, including spectators.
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

lemma Tested.trial_series (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L)
    (j : ℕ) (v : Fin (2*p) → ℂ) :
    (h.trial hw hR hm hn j).expansion v =
      formal (F.stepSeries t m n (F.varyAcross r j v)) s := rfl

def model (F : Family ι (Mat α)) (t : Finset ι) (p s m n : ℕ) (z : ℂ) :=
  trial (F.stepSeries t m n (fun _ => 1)) p s z

lemma Tested.trial_physical (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L)
    (j : ℕ) (z : ℂ) :
    (h.trial hw hR hm hn j).value (fun _ => 1) z = F.model t p s m n z := by
  change Kpz.Yangian.Corrected.Symmetric.trial (F.stepSeries t m n (F.varyAcross r j (fun _ : Fin (2*p) => 1))) p s z = _
  rw [at_physical]
  rfl

lemma Tested.model_near (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L)
    {z : ℂ} (hz : ‖z‖ < b) : ‖F.model t p s m n z - 1‖ ≤ 1/2 := by
  rw [← h.trial_physical hw hR hm hn n]
  refine (h.trial hw hR hm hn n).close _ (fun _ => ?_) z hz
  rw [norm_one]
  exact Real.one_le_sqrt.mpr (by exact_mod_cast hR.size.le)

open Ring
variable [DecidableEq ι]

theorem Tested.shorten (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hl : l ≤ m) (hm : m+2*p*r ≤ j) (hj : j+1-l ≤ L)
    {z : ℂ} (hz : ‖z‖ ≤ b/2) :
    ‖F.model t p s l (j+1) z * inverse (F.model t p s l j z) -
      F.model t p s m (j+1) z * inverse (F.model t p s m j z)‖
      ≤ (8 + 480 * p) / (s:ℝ)^p := by
  have hlj : l ≤ j := by omega
  have hmj : m ≤ j := by omega
  rw [← h.trial_physical hw hR (hlj.trans (Nat.le_succ _)) hj j,
    ← h.trial_physical hw hR hlj (by omega) j,
    ← h.trial_physical hw hR (hmj.trans (Nat.le_succ _)) (by omega) j,
    ← h.trial_physical hw hR hmj (by omega) j]
  refine Trial.shorter hR.positive hR.size univ (by simp) hz ?_ (fun _ => by simp)
  intro v _ a _ hv
  let k := cutAt r j a
  have hmk : m ≤ k := le_trans (by omega : m ≤ j-2*p*r) (cuts_between a).1
  have hlk := hl.trans hmk
  have hkj : k ≤ j := (cuts_between a).2
  have hkk := hkj.trans (Nat.le_succ j)
  refine ⟨h.trial hw hR hkk (by omega) j,h.trial hw hR hkj (by omega) j,
    h.trial hw hR hlk (by omega) j,h.trial hw hR hmk (by omega) j,?_⟩
  have hs := Nat.zero_lt_one.trans hR.size
  have H := h.crossing (j:=j) a v hv
  simp only [trial_series]
  exact ⟨h.cut hlk hkk hs H,h.cut hlk hkj hs H,h.cut hmk hkk hs H,h.cut hmk hkj hs H⟩

end Cartesian.Family
end Kpz.Yangian.Corrected
