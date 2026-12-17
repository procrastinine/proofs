import Kpz.YangianCorrected.ReversedTrial
import Kpz.YangianCorrected.WindowQuotient
import Kpz.YangianCorrected.FusedEnds

/-!
# Varying one local correction alongside all selected cuts

A one-site term cannot cross an internal cut. Its multiplier may
therefore vary throughout a fixed disc while any selection of cuts
is severed.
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


def insert (i : ι) (c : ℂ) (v : ι → ℂ) (z : ℂ) := Function.update v i (1+c*z)

lemma insert_initial (i : ι) (c : ℂ) :
    insert i c (fun _ => 1) 0 = fun _ => 1 := by simp [insert]

lemma insert_diff (i : ι) (c : ℂ) (v : ι → ℂ) (a : ι) :
    Differentiable ℂ (fun z => insert i c v z a) := by
  by_cases h : a = i
  · simp only [h,insert,Function.update_self]
    fun_prop
  · simp [insert,Function.update_of_ne h]

def moved (F : Family ι (Mat α)) (t : Finset ι) (p s m n : ℕ)
    (x : ℂ) (i : ι) (c : ℂ) (z : ℂ) :=
  Symmetric.trial (F.stepSeries t m n (insert i c (fun _ => 1) z)) p s x

lemma moved_initial (F : Family ι (Mat α)) (t : Finset ι) (p s m n : ℕ)
    (x : ℂ) (i : ι) (c : ℂ) : F.moved t p s m n x i c 0 = F.model t p s m n x := by
  rw [moved,insert_initial]
  rfl

lemma moved_diff (F : Family ι (Mat α)) (t : Finset ι) (p s m n : ℕ)
    (x : ℂ) (i : ι) (c : ℂ) : Differentiable ℂ (F.moved t p s m n x i c) :=
  trial_diff (F.encoded.passage_diff m n _ (insert_diff i c _)) _ _ _

lemma stepSeries_unchanged (F : Family ι (Mat α)) (t : Finset ι)
    (hi : i ∉ F.active t m n) (v : ι → ℂ) (z c : ℂ) :
    F.stepSeries t m n (insert i c v z) = F.stepSeries t m n v := by
  have he : ∑ a ∈ F.active t m n, insert i c v z a • F.encoded.term a =
      ∑ a ∈ F.active t m n, v a • F.encoded.term a := by
    refine sum_congr rfl fun a ha => ?_
    rw [insert,Function.update_of_ne (show a ≠ i by rintro rfl; exact hi ha)]
  simp only [stepSeries,Chain.passage,Chain.parameter,he]

lemma insert_bound {v : ι → ℂ} {z : ℂ} (hs : 4 ≤ s)
    (hv : ∀ a, ‖v a‖ ≤ Real.sqrt s) (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (a : ι) : ‖insert i c v z a‖ ≤ Real.sqrt s := by
  by_cases h : a = i
  · rw [h,insert,Function.update_self]
    have H : (2:ℝ) ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hs)
    refine (norm_add_le ..).trans ?_
    rw [norm_one,norm_mul]
    linarith [mul_le_mul hc hz (norm_nonneg _) (by norm_num)]
  · rw [insert,Function.update_of_ne h]
    exact hv a

lemma insert_horizontal (F : Family ι (Mat α)) (i : ι) (c z : ℂ) (r j : ℕ)
    (v : Fin (2*p) → ℂ) (a : Fin (2*p)) (u : ι) :
    Differentiable ℂ (fun y => insert i c (F.varyAcross r j (Function.update v a y)) z u) := by
  by_cases hu : u = i
  · simp [insert,hu]
  · simp only [insert,Function.update_of_ne hu]
    exact F.varying_differentiable _ _ _ _ _

lemma Tested.insert_crossing (h : F.Tested t r)
    (hi : F.hi i ≤ F.lo i + 1) (c z : ℂ)
    (a : Fin (2*p)) (v : Fin (2*p) → ℂ) (hv : v a = 0)
    (u : ι) (hu : u ∈ t) (hl : F.lo u < cutAt r j a) (hr : cutAt r j a < F.hi u) :
    insert i c (F.varyAcross r j v) z u = 0 := by
  have hne : u ≠ i := by rintro rfl; omega
  rw [insert,Function.update_of_ne hne,h.crossing a v hv u hu hl hr]

variable [Nonempty α] {b : ℝ} {x z : ℂ}

def Tested.insert_trial (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L)
    (j : ℕ) (i : ι) (hs : 4 ≤ s) (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    Trial (PairM (SymIdx 2 s) α) (Fin (2*p)) p s b :=
  build (fun v => F.stepSeries t m n (insert i c (F.varyAcross r j v) z))
    (Nat.zero_lt_one.trans hR.size) hR.small hR.disc
    (fun v a => F.encoded.passage_diff m n (F.active t m n) (F.insert_horizontal i c z r j v a))
    (fun _ hv => h.controlled hw hR hm hn
      (insert_bound hs (varyAcross_bound (Nat.zero_lt_one.trans hR.size) hv) hc hz))

lemma Tested.insert_series (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L)
    (j : ℕ) (i : ι) (hs : 4 ≤ s) (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ 1) (v : Fin (2*p) → ℂ) :
    (h.insert_trial hw hR hm hn j i hs hc hz).expansion v =
      formal (F.stepSeries t m n (insert i c (F.varyAcross r j v) z)) s := rfl

lemma Tested.insert_value (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L)
    (j : ℕ) (i : ι) (hs : 4 ≤ s) (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ 1) (x : ℂ) :
    (h.insert_trial hw hR hm hn j i hs hc hz).value (fun _ => 1) x =
      F.moved t p s m n x i c z := by
  change Symmetric.trial (F.stepSeries t m n
    (insert i c (F.varyAcross r j (fun _ : Fin (2*p) => 1)) z)) p s x = _
  rw [at_physical]
  rfl

end Cartesian.Family
end Kpz.Yangian.Corrected

