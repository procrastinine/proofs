module

public import Quench.Protocol.Sources
public import Mathlib.Analysis.BoundedVariation

/-!
# Uniform approximation of drives of bounded variation

Sample the left endpoint on each of a fixed number of equal
intervals. The last sampled value is kept at the final time. This
does not enlarge the variation. The exact integrated error bound is
the mesh width times the original variation.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory
open scoped ENNReal Interval

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {T : ℝ} {N k : ℕ}

def width (T : ℝ) (N : ℕ) := T / ((N:ℝ)+1)

def node (T : ℝ) (N k : ℕ) := (k:ℝ)*width T N

def meshIndex (T : ℝ) (N : ℕ) (s : ℝ) : Fin (N+1) :=
  ⟨min ⌊s / width T N⌋₊ N,Nat.lt_succ_of_le (min_le_right _ _)⟩

def steps (T : ℝ) (N : ℕ) (v : Fin (N+1) → E) (s : ℝ) := v (meshIndex T N s)

def samples (T : ℝ) (N : ℕ) (f : ℝ → E) (j : Fin (N+1)) := f (node T N j.val)

def sampled (T : ℝ) (N : ℕ) (f : ℝ → E) := steps T N (samples T N f)

def driveDistance (T : ℝ) (f g : ℝ → E) := ∫ s in (0:ℝ)..T, ‖f s - g s‖

theorem width_pos (hT : 0 < T) (N : ℕ) : 0 < width T N := by unfold width; positivity

theorem node_zero (T : ℝ) (N : ℕ) : node T N 0 = 0 := by simp [node]

theorem node_last (T : ℝ) (N : ℕ) : node T N (N+1) = T := by
  simp only [node,width,Nat.cast_add,Nat.cast_one]
  field

theorem node_mono (hT : 0 < T) (N : ℕ) : Monotone (node T N) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (width_pos hT _).le

theorem node_mem (hT : 0 < T) (hk : k ≤ N+1) : node T N k ∈ Icc (0:ℝ) T :=
  ⟨(node_zero T N) ▸ node_mono hT N (Nat.zero_le k),
   (node_mono hT N hk).trans_eq (node_last _ _)⟩

theorem meshIndex_mono (hT : 0 < T) (N : ℕ) : Monotone (meshIndex T N) := by
  intro s t hst
  exact min_le_min (Nat.floor_mono
    (div_le_div_of_nonneg_right hst (width_pos hT N).le)) le_rfl

theorem sampled_variation (hT : 0 < T) (N : ℕ) (f : ℝ → E) :
    eVariationOn (sampled T N f) (Icc 0 T) ≤ eVariationOn f (Icc 0 T) := by
  let φ := fun s => node T N (meshIndex T N s).val
  have hm : Monotone φ := fun _ _ h => node_mono hT N (meshIndex_mono hT N h)
  exact eVariationOn.comp_le_of_monotoneOn f φ (hm.monotoneOn _)
    (fun t _ => node_mem hT (meshIndex T N t).isLt.le)

omit [NormedAddCommGroup E] in
theorem sampled_on_interval (hT : 0 < T) (hk : k < N+1) {s : ℝ}
    (hs : s ∈ Ico (node T N k) (node T N (k+1))) :
    sampled T N f s = f (node T N k) := by
  have hw := width_pos hT N
  have hp : 0 ≤ s := (node_mem hT hk.le).1.trans hs.1
  have hf : ⌊s / width T N⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg hp hw.le),le_div_iff₀ hw,div_lt_iff₀ hw]
    exact ⟨hs.1,by simpa [node] using hs.2⟩
  simp [sampled,steps,samples,meshIndex,hf,min_eq_left (Nat.le_of_lt_succ hk)]

theorem mesh_subset (hT : 0 < T) (hk : k < N+1) :
    Icc (node T N k) (node T N (k+1)) ⊆ Icc (0:ℝ) T :=
  Icc_subset_Icc (node_mem hT hk.le).1 (node_mem hT (Nat.succ_le_of_lt hk)).2

theorem mesh_error (hT : 0 < T) (hk : k < N+1)
    (hf : BoundedVariationOn f (Icc (0:ℝ) T)) :
    (∫ t in node T N k..node T N (k+1), ‖f t - sampled T N f t‖) ≤
      (eVariationOn f (Icc (node T N k) (node T N (k+1)))).toReal * width T N := by
  rw [intervalIntegral.integral_of_le (node_mono hT N (Nat.le_succ k)),
    ← integral_Ico_eq_integral_Ioc]
  have hl : volume (Ico (node T N k) (node T N (k+1))) < ∞ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have he : volume.real (Ico (node T N k) (node T N (k+1))) = width T N := by
    rw [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr (node_mono hT N (Nat.le_succ k)))]
    simp only [node,Nat.cast_succ]
    ring
  rw [← he]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hl
  intro t ht
  rw [norm_norm,sampled_on_interval hT hk ht,← dist_eq_norm]
  exact (hf.mono (mesh_subset hT hk)).dist_le ⟨ht.1,ht.2.le⟩ ⟨le_rfl,ht.1.trans ht.2.le⟩

theorem driveDistance_sampled (hT : 0 < T) (N : ℕ)
    (hf : BoundedVariationOn f (Icc (0:ℝ) T)) :
    driveDistance T f (sampled T N f) ≤ (eVariationOn f (Icc 0 T)).toReal * width T N := by
  have hg : BoundedVariationOn (sampled T N f) (Icc 0 T) :=
    ne_top_of_le_ne_top hf (sampled_variation hT N f)
  have hi (k : ℕ) (hk : k < N+1) :
      IntervalIntegrable (fun t => ‖f t - sampled T N f t‖) volume
      (node T N k) (node T N (k+1)) := by
    have hs : uIcc (node T N k) (node T N (k+1)) ⊆ Icc (0:ℝ) T := by
      rw [uIcc_of_le (node_mono hT N (Nat.le_succ k))]
      exact mesh_subset hT hk
    exact ((hf.intervalIntegrable hs).sub (hg.intervalIntegrable hs)).norm
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  have hv := eVariationOn.sum' f (node_mono hT N) (n := N+1)
  rw [node_zero,node_last] at he hv
  rw [driveDistance,← he,← hv,ENNReal.toReal_sum,Finset.sum_mul]
  · exact Finset.sum_le_sum fun k hk => mesh_error hT (Finset.mem_range.mp hk) hf
  intro k hk
  exact hf.mono (mesh_subset hT (Finset.mem_range.mp hk))

end Quench.Protocol
end
