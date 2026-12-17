import Kpz.ThermalPressure.Odds
import Kpz.ThermalPressure.Rim

/-!
# The fusion recurrence bounds width differences independently of register dimension
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


def forward (F : Family d) : Family d := fun i z => F (i.1,i.2+1) z - F i z

lemma rearrange (F : Family d) :
    hor F - (2:ℂ) • F =
      (1 + odds) * ((rim F - (2:ℂ) • F) - defect F) - odds * (ver F - (2:ℂ) • F) := by
  funext i z
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,defect]
  have he := odds_eq i z
  unfold priorWeight at he
  linear_combination (ver F i z - hor F i z) * he

lemma lateral_bound {F : Family d} (hh : Hol F) (he : Growth 2 5 F)
    (hd : Growth 0 5 (defect F)) :
    Growth 0 5 (hor F - (2:ℂ) • F) := by
  rw [rearrange]
  have h₀ := (he.central hh).relax (s:=5) (r:=0) (by decide) (by decide)
  exact ((h₀.sub hd).denominator).sub ((he.ver.sub (he.smul _)).odds)

lemma drift {f : ℕ → ℂ} {s : ℕ} {δ : ℝ}
    (he : ∀ j, j < s → ‖f (j+2)+f j - 2*f (j+1)‖ ≤ δ)
    (l : ℕ) (hl : l ≤ s) :
    ‖f (l+1)-f l - (f 1 - f 0)‖ ≤ l*δ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.cast_succ,add_mul,one_mul,show f (l.succ+1)-f l.succ - (f 1 - f 0) =
      f (l+1)-f l-(f 1-f 0) + (f (l+2)+f l-2*f (l+1)) by rw [Nat.succ_eq_add_one];ring]
    exact (norm_add_le ..).trans (add_le_add (ih (Nat.le_of_succ_le hl)) (he l hl))

lemma interpolation {f : ℕ → ℂ} {s : ℕ} {H D : ℝ} (hs : 1 ≤ s)
    (hD : 0 ≤ D) (he : ∀ j, j+2 ≤ s → ‖f (j+2)+f j - 2*f (j+1)‖ ≤ D)
    (h₀ : ‖f 0‖ ≤ H) (h₁ : ‖f s‖ ≤ H) :
    ‖f 1-f 0‖ ≤ (H+H+s^2*D)/s := by
  have h (i : ℕ) (hi : i ∈ Finset.range s) : ‖f (i+1)-f i-(f 1-f 0)‖ ≤ s*D := by
    rw [Finset.mem_range] at hi
    refine (drift (s:=s-1) (fun j hj => he j (by omega)) i (by omega)).trans ?_
    gcongr
  have hm := (norm_sum_le ..).trans (Finset.sum_le_sum h)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub,Finset.sum_const,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,nsmul_eq_mul,←mul_assoc,←sq,norm_sub_rev] at hm
  rw [le_div_iff₀ (by exact_mod_cast hs : (0:ℝ) < s),mul_comm,←Complex.norm_natCast,
    ←norm_mul,Complex.norm_natCast,add_comm (H+H)]
  exact (norm_le_norm_sub_add _ (f s-f 0)).trans
    (add_le_add hm ((norm_sub_le ..).trans (add_le_add h₁ h₀)))

lemma width_double (a : Jet.Plane d) (n j : ℕ) (hj : j ≤ n+1) :
    touching (a,n) (a,n+j) := by
  have he : (j:ℝ) ≤ n+1 := by exact_mod_cast hj
  unfold touching width
  simp only [Nat.cast_add]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) j]

theorem gradient_bound {F : Family d} (hh : Hol F) (he : Growth 2 5 F)
    (hd : Growth 0 5 (defect F)) : Growth 1 5 (forward F) := by
  obtain ⟨C,hC,h⟩ := he.touch
  obtain ⟨D,hD,g⟩ := (lateral_bound hh he hd).touch
  refine ⟨C+C+D,by positivity,(h.and g).mono ?_⟩
  rintro ⟨a,n⟩ z ⟨hf,hg⟩
  let W := scale (a,n) z
  have hp : 0 < W := zero_lt_one.trans_le (scale_one _ _)
  have ht : 0 < (n:ℝ)+1 := by positivity
  let f := fun l => F (a,n+l) z
  have hu (j : ℕ) (hj : j+2 ≤ n+1) :
      ‖f (j+2)+f j - 2*f (j+1)‖ ≤ D/W^5 := by
    have hb := hg _ (width_double a n (j+1) (by omega))
    have hn : n+(j+1) ≠ 0 := by omega
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hor_eq,ite_eq_right hn,
      show n+(j+1)-1=n+j by omega,show n+(j+1)+1=n+(j+2) by omega,pow_zero,mul_one] at hb
    rw [add_comm]
    exact hb
  have h₀ := hf _ (width_double a n 0 (by omega))
  have h₁ := hf _ (width_double a n (n+1) le_rfl)
  refine (interpolation (s:=n+1) (by omega) (by positivity) hu h₀ h₁).trans_eq ?_
  unfold W
  simp only [width,Nat.cast_succ,pow_one]
  field_simp

end Kpz.ThermalPressure
