module

public import Quench.Protocol.Statistical

/-!
# Uniform meshes as finite trains

The preparing field occupies index zero. Replacing a drive by
its left endpoint samples adds only the initial switch to the
variation budget. For two sampled drives the integrated field
difference appearing in the finite trajectory estimate is their
ordinary time integral.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory Finset
open scoped ENNReal Interval

variable {E κ : Type*} {T R V : ℝ} {N k : ℕ}

def trainList (h : E) (u : Fin (N+1) → E) : ℕ → E
  | 0 => h
  | i+1 => u ⟨min i N, Nat.lt_succ_of_le (min_le_right _ _)⟩

def meshControls (T : ℝ) (N : ℕ) (h : E) (f : ℝ → E) := trainList h (samples T N f)

def meshTimes (T : ℝ) (N : ℕ) (_ : ℕ) := width T N

theorem trainList_continuous [TopologicalSpace E] (N : ℕ) :
    Continuous (fun p : E × (Fin (N+1) → E) => trainList p.1 p.2) := by
  apply continuous_pi
  intro i
  cases i with
  | zero => exact continuous_fst
  | succ i => exact (continuous_apply _).comp continuous_snd

theorem elapsed_mesh (T : ℝ) (N : ℕ) : elapsed (meshTimes T N) (N+1) = T := by
  simpa only [elapsed,meshTimes,Finset.sum_const,Finset.card_range,nsmul_eq_mul,node] using
    node_last T N

theorem meshControls_initial (T : ℝ) (N : ℕ) (h : E) (f : ℝ → E) :
    meshControls T N h f 0 = h := rfl

theorem meshControls_step (T : ℝ) (h : E) (f : ℝ → E) (hk : k ≤ N) :
    meshControls T N h f (k+1) = f (node T N k) := by
  simp [meshControls,trainList,samples,min_eq_left hk]

section
variable [NormedAddCommGroup E] {f g : ℝ → E}

theorem sampled_switches (hT : 0 < T) (hv : 0 ≤ V)
    (hf : f ∈ drives E T R V) (N : ℕ) :
    ∑ i ∈ range N, ‖f (node T N (i+1)) - f (node T N i)‖ ≤ V := by
  have he := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (n := N)
    ((node_mono hT N).monotoneOn _) (fun _ hi => node_mem hT (Nat.le_succ_of_le hi))
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.trans hf.2)
  rw [ENNReal.toReal_ofReal hv,ENNReal.toReal_sum (by intro i _; exact edist_ne_top _ _)] at hu
  simpa only [← dist_edist,dist_eq_norm] using hu

theorem drive_integrable (hT : 0 < T) (hf : f ∈ drives E T R V) :
    IntervalIntegrable f volume 0 T := by
  have hb : BoundedVariationOn f (Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf.2
  exact hb.intervalIntegrable (by rw [uIcc_of_le hT.le])

theorem sampled_distance (hT : 0 < T) (hv : 0 ≤ V)
    (hf : f ∈ drives E T R V) (N M : ℕ) :
    driveDistance T (sampled T N f) (sampled T M f) ≤ V * width T N + V * width T M := by
  have hi := drive_integrable hT hf
  have h₁ := drive_integrable hT (sampled_admissible hf hT N)
  have h₂ := drive_integrable hT (sampled_admissible hf hT M)
  apply le_trans _ (add_le_add (sampled_close hf hT hv N) (sampled_close hf hT hv M))
  rw [driveDistance,driveDistance,driveDistance,← intervalIntegral.integral_add
    (hi.sub h₁).norm (hi.sub h₂).norm]
  exact intervalIntegral.integral_mono_on hT.le (h₁.sub h₂).norm
    ((hi.sub h₁).norm.add (hi.sub h₂).norm) fun t _ => by
      rw [norm_sub_rev (f t) (sampled T N f t)]
      exact norm_sub_le_norm_sub_add_norm_sub _ (f t) _

theorem sampled_distance_integral (hT : 0 < T)
    (hf : f ∈ drives E T R V) (hg : g ∈ drives E T R V) (N : ℕ) :
    driveDistance T (sampled T N f) (sampled T N g) =
      ∑ k ∈ range (N+1), width T N * ‖f (node T N k)-g (node T N k)‖ := by
  have hv {q : ℝ → E} (hq : q ∈ drives E T R V) :
      BoundedVariationOn (sampled T N q) (Icc (0:ℝ) T) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sampled_admissible hq hT N).2
  have hi (i : ℕ) (hi : i < N+1) :
      IntervalIntegrable (fun t => ‖sampled T N f t - sampled T N g t‖) volume
        (node T N i) (node T N (i+1)) := by
    have hs : uIcc (node T N i) (node T N (i+1)) ⊆ Icc (0:ℝ) T := by
      rw [uIcc_of_le (node_mono hT N (Nat.le_succ i))]
      exact mesh_subset hT hi
    exact (((hv hf).intervalIntegrable hs).sub ((hv hg).intervalIntegrable hs)).norm
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [node_zero,node_last] at he
  rw [driveDistance,← he]
  refine Finset.sum_congr rfl fun i hm => ?_
  have hh := node_mono hT N (Nat.le_succ i)
  rw [intervalIntegral.integral_of_le hh,← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun (g := fun _ => ‖f (node T N i)-g (node T N i)‖)
      measurableSet_Ico (fun _ ht => by
        rw [sampled_on_interval hT (mem_range.mp hm) ht,sampled_on_interval hT (mem_range.mp hm) ht]),
    setIntegral_const,Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hh),smul_eq_mul]
  simp only [node,Nat.cast_succ]
  ring

end

variable [Fintype κ] {f g : ℝ → κ → ℝ} {h : κ → ℝ}

theorem mesh_bound (hT : 0 < T) (hv : 0 ≤ V) (hf : f ∈ drives (κ → ℝ) T R V)
    (hh : ‖h‖ ≤ R) (N : ℕ) :
    SwitchBound (meshControls T N h f) (N+1) R (V+2*R) where
  strength i hi := by
    cases i with
    | zero => exact hh
    | succ k =>
      rw [meshControls_step T h f (by omega : k ≤ N)]
      exact hf.1 _ (node_mem hT (by omega))
  variation := by
    rw [sum_range_succ',meshControls_initial,meshControls_step T h f (Nat.zero_le N)]
    have he := add_le_add (hf.1 _ (node_mem hT (N := N) (Nat.zero_le _))) hh
    rw [two_mul]
    refine add_le_add (le_trans ?_ (sampled_switches hT hv hf N))
      ((norm_sub_le _ _).trans he)
    apply le_of_eq
    refine Finset.sum_congr rfl fun i hi => ?_
    have h₁ := mem_range.mp hi
    rw [meshControls_step T h f (show i+1 ≤ N from h₁),meshControls_step T h f h₁.le]

theorem integrated_mesh (hT : 0 < T) (hf : f ∈ drives (κ → ℝ) T R V)
    (hg : g ∈ drives (κ → ℝ) T R V) (h : κ → ℝ) (N : ℕ) :
    integratedChange (meshControls T N h f) (meshControls T N h g) (meshTimes T N) (N+1) =
      driveDistance T (sampled T N f) (sampled T N g) := by
  rw [integratedChange,sampled_distance_integral hT hf hg]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [meshTimes,abs_of_pos (width_pos hT _),meshControls_step T h f hk,meshControls_step T h g hk]

end Quench.Protocol
end
