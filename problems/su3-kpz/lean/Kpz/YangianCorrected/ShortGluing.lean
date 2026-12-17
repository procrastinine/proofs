import Kpz.YangianCorrected.MarkedSize
import Kpz.YangianCorrected.ConsistentWindows

/-!
# Uniform gluing on a short interval

Removing all local corrections changes the trial matrix by order
one over the spin size. The remaining formal series factors across
every cut. This gives a bound on the actual join on a complex disc.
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
variable [DecidableEq ι] [Nonempty α] {b : ℝ} {z : ℂ}

def Tested.variables (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L) :
    Trial (PairM (SymIdx 2 s) α) ι p s b :=
  build (F.stepSeries t m n) (Nat.zero_lt_one.trans hR.size) hR.small hR.disc
    (fun v a => F.encoded.passage_diff m n (F.active t m n)
      (fun i => by by_cases hi : i = a <;> simp [hi]))
    (fun _ hv => h.controlled hw hR hm hn hv)

def bare (F : Family ι (Mat α)) (t : Finset ι) (p s m n : ℕ) :=
  Symmetric.trial (F.stepSeries t m n 0) p s

lemma Tested.bare_split (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ k) (hk : k ≤ n) (hn : n-m ≤ L) (hz : ‖z‖ ≤ b/2) :
    ‖F.bare t p s m n z - F.bare t p s k n z * F.bare t p s m k z‖ ≤
      6 / (s:ℝ)^p :=
  Trial.factor (X:=h.variables hw hR (hm.trans hk) hn)
    (U:=h.variables hw hR hk (by omega)) (W:=h.variables hw hR hm (by omega))
    (v:=0) hR.positive (Nat.zero_lt_one.trans hR.size) (fun _ => by simp) hz
    (h.cut hm hk (Nat.zero_lt_one.trans hR.size) (fun _ _ _ _ => rfl))

def shiftBudget (L p : ℕ) (K : ℝ) :=
  variationCost L K + Symmetric.error p 1 (budget L K)

lemma shiftBudget_nonneg (L p : ℕ) (K : ℝ) : 0 ≤ shiftBudget L p K :=
  add_nonneg (variationCost_nonneg ..) (by unfold Symmetric.error;positivity)

lemma div_power_le {A : ℝ} (ha : 0 ≤ A) (hs : 0 < s) (hp : 0 < p) :
    A / (s:ℝ)^p ≤ A / (s:ℝ) :=
  div_le_div_of_nonneg_left ha (by positivity)
    (le_self_pow₀ (by exact_mod_cast hs) hp.ne')

omit [DecidableEq ι] in
lemma Intervals.bare_error (U : F.Intervals t L K p s) (h : F.Tested t r)
    (hw : F.Windows t L K) (hR : Ready L K b p s) (hs : 4 ≤ s) (hp : 0 < p)
    (hm : m < n) (hn : n-m ≤ L) (hz : ‖z‖ ≤ 1/2) :
    ‖U.value m n z - F.bare t p s m n z‖ ≤ shiftBudget L p K / s := by
  have hi := (U.valid m n hm hn).close z hz
  have hh := h.variation hw hR hs hm.le hn (u:=fun _ => 1) (v:=0)
    (fun _ => by norm_num) (fun _ => by simp) (hz.trans (by norm_num))
  rw [shiftBudget,add_comm,add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hi.trans ?_) hh)
  unfold Symmetric.error
  rw [Nat.cast_one,one_pow,div_one]
  exact div_power_le (by positivity) (by omega) hp

lemma Tested.bare_norm (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m ≤ L) (hz : ‖z‖ ≤ b/2) :
    ‖F.bare t p s m n z‖ ≤ 2 :=
  (h.variables hw hR hm hn).norm (v:=0) (fun _ => by simp)
    (by linarith [hR.positive] : ‖z‖ < b)

def glueCost (L p : ℕ) (K : ℝ) := 6 * shiftBudget L p K + 6

lemma glueCost_nonneg (L p : ℕ) (K : ℝ) : 0 ≤ glueCost L p K := by
  have := shiftBudget_nonneg L p K
  unfold glueCost
  positivity

lemma Intervals.short_glue (U : F.Intervals t L K p s) (h : F.Tested t r)
    (hw : F.Windows t L K) (hR : Ready L K b p s) (hs : 4 ≤ s) (hp : 0 < p)
    (hm : m < k) (hk : k < n) (hn : n-m ≤ L) (hz : ‖z‖ ≤ b/2)
    (hsmall : ‖U.value m k z‖ ≤ 3) :
    ‖U.value m n z - U.value k n z * U.value m k z‖ ≤ glueCost L p K / s := by
  have hz' : ‖z‖ ≤ 1/2 := by linarith [hR.small]
  let X := F.bare t p s m n z
  let Y := F.bare t p s k n z
  let W := F.bare t p s m k z
  have h₀ := U.bare_error h hw hR hs hp (hm.trans hk) hn hz'
  have h₁ := U.bare_error h hw hR hs hp hk (by omega) hz'
  have h₂ := U.bare_error h hw hR hs hp hm (by omega) hz'
  have h₃ := (h.bare_split hw hR hm.le hk.le hn hz).trans
    (div_power_le (by norm_num) (by omega) hp)
  have h₄ : ‖Y‖ ≤ 2 := h.bare_norm hw hR hk.le (by omega) hz
  have h₅ : ‖U.value k n z * U.value m k z - Y * W‖ ≤
      shiftBudget L p K / s * 3 + 2 * (shiftBudget L p K / s) := by
    rw [show U.value k n z * U.value m k z - Y * W =
      (U.value k n z - Y) * U.value m k z + Y * (U.value m k z - W) by noncomm_ring]
    exact (norm_add_le ..).trans (add_le_add
      ((norm_mul_le ..).trans (mul_le_mul h₁ hsmall (norm_nonneg _)
        ((norm_nonneg _).trans h₁)))
      ((norm_mul_le ..).trans (mul_le_mul h₄ h₂ (norm_nonneg _) (by norm_num))))
  rw [norm_sub_rev] at h₅
  refine (norm_sub_le_norm_sub_add_norm_sub _ X _).trans
    ((add_le_add h₀ ((norm_sub_le_norm_sub_add_norm_sub _ (Y*W) _).trans
      (add_le_add h₃ h₅))).trans_eq ?_)
  unfold glueCost
  ring

end Cartesian.Family
end Kpz.Yangian.Corrected

