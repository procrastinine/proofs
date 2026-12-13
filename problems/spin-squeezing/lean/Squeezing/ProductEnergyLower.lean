module

public import Squeezing.ProductEnergyPartition

@[expose] public section

/-!
# Lower bound for the ordered reference partition function

A spin ladder of height j contributes at least a constant times the
first min(j+1, √N) positive charge levels. For large j this supplies
the whole factor √N, while for small j the gap in the square completion
already pays for that factor. A geometric sum along each ladder then
compares the partition function from below with a single product trace.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators HybridCasimir HybridGibbs GuardHilbert Layer.Thermal Axial

variable {N : ℕ} {K : Op N} {u v m β J a : ℝ}

def span (N : ℕ) (t : ℝ) := min (max t 0) (steps N:ℝ)

theorem span_step (hN : 0 < N) (hv : 0 ≤ v) (t : ℝ) :
    span N (t+1) - span N t ≤ Real.exp (4*v) * Real.exp (-(v*t^2/N)) := by
  have hs := steps_pos N
  obtain ht|ht := le_or_gt (t+1) 0
  · have h : t ≤ 0 := by linarith
    rw [span,span,max_eq_right ht,max_eq_right h,sub_self]
    positivity
  obtain hl|hl := le_or_gt (steps N:ℝ) t
  · have h : (steps N:ℝ) ≤ t+1 := by linarith
    rw [span,span,min_eq_right (h.trans (le_max_left _ _)),
      min_eq_right (hl.trans (le_max_left _ _)),sub_self]
    positivity
  have hu : t^2 ≤ 4*(N:ℝ) := by
    rw [←sq_abs]
    have hh : 1 ≤ (steps N:ℝ) := by simp [steps]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith only [ht,hh],hl.le⟩) 2).trans (steps_upper hN)
  apply le_trans (b := (1:ℝ))
  · rw [span,span,max_eq_left ht.le,min_eq_left (max_le hl.le hs.le),sub_le_iff_le_add]
    exact (min_le_left _ _).trans (by linarith only [le_max_left t (0:ℝ)])
  rw [←Real.exp_add,Real.one_le_exp_iff]
  have h := (div_le_iff₀ (show (0:ℝ) < N by positivity)).mpr
    (show v*t^2 ≤ 4*v*N by linarith only [mul_le_mul_of_nonneg_left hu hv])
  linarith only [h]

theorem ladder_span {ι : Type*} [Fintype ι] {E q r : ι → ℝ}
    (d : Entries E q r) (N : ℕ) (w : ι → ℝ)
    (he : ∀ i j, d.normalize.p i j ≠ 0 → w i = w j) :
    ∑ i, (if r i = 0 then w i*span N (q i+1) else 0) =
      ∑ i, w i*(span N (q i+1) - span N (q i)) := by
  let P := d.normalize.p
  let g := fun i => w i*span N (q i+1)
  let f := fun i => w i*span N (q i)
  have hP (i j : ι) : P i j*g i = P i j*f j := by
    by_cases h : P i j = 0
    · rw [h,zero_mul,zero_mul]
    unfold g f
    rw [he i j h,d.normalize.step i j h]
  have hc (j : ι) : (∑ i, P i j)*f j = f j := by
    rcases d.normalize.col j with h|⟨_,h⟩
    · rw [show (∑ i,P i j) = 1 from h,one_mul]
    unfold f span
    rw [max_eq_right h,min_eq_left (steps_pos N).le,mul_zero,mul_zero]
  have hr (i : ι) : (∑ j, P i j)*g i = g i - (if r i = 0 then g i else 0) := by
    have hs : (∑ j, P i j) = r i/r i := by
      change ∑ j, d.a i j / r i = _
      rw [←Finset.sum_div,d.row]
    rw [hs]
    by_cases h : r i = 0 <;> simp [h]
  have ht : ∑ i, (∑ j, P i j)*g i = ∑ j, (∑ i, P i j)*f j := by
    simp_rw [Finset.sum_mul,hP]
    exact Finset.sum_comm
  simp_rw [hr,hc] at ht
  rw [Finset.sum_sub_distrib] at ht
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  change (∑ i, if r i = 0 then g i else 0) = (∑ i, g i) - ∑ i, f i
  linarith only [ht]

theorem ladder_lower (s : QuarticThermal.Levels (casimir N) K) (hN : 0 < N)
    (u : ℝ) (hv : 0 ≤ v) :
    ∑ i, (if s.r i = 0 then Real.exp (u*s.E i/N)*span N (s.m i+1) else 0) ≤
      Real.exp (4*v) * total s u v := by
  rw [ladder_span s.d N (fun i => Real.exp (u*s.E i/N)) (fun i j h => by
      rw [s.d.conserved i j h]),total,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (Real.exp (4*v))]
  exact mul_le_mul_of_nonneg_left (span_step hN hv _) (Real.exp_pos _).le

def shortFactor (u m : ℝ) := 1 + 8 / (u*m^2) * Real.exp (8*u)

theorem short_bound (hN : 0 < N) (hu : 0 < u) (hm : 0 < m) {t : ℝ}
    (ht : t ≤ (steps N:ℝ)) :
    steps N * Real.exp (2*(u*m)*t - u*N*m^2) ≤ shortFactor u m := by
  have hn : 0 < (N:ℝ) := by positivity
  have hs := steps_pos N
  have hs' : 1 ≤ (steps N:ℝ) := by simp [steps]
  have h₁ : 2*(u*m)*t - u*N*m^2 + (u*m^2*N/2) ≤ 8*u := by
    have h₂ : 2*m*steps N ≤ (N:ℝ)*m^2/2 + 8 := by
      have h₃ := steps_upper hN
      apply le_of_mul_le_mul_right _ hn
      nlinarith only [sq_nonneg (m*N-2*(steps N:ℝ)),h₃]
    linarith only [mul_le_mul_of_nonneg_left h₂ hu.le,
      mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(u*m) by positivity)]
  have h₄ : (steps N:ℝ) ≤ 8 / (u*m^2) * Real.exp (u*m^2*N/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (u*m^2*N/2)) (show 0 ≤ 8 / (u*m^2) by positivity))
    have h₅ : (steps N:ℝ) ≤ 4*N := by nlinarith only [steps_upper hN,hs']
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ u*m^2 by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le)
  rw [shortFactor,mul_assoc,←Real.exp_add,add_comm (u*m^2*N/2)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁)
    (by positivity)).trans (le_add_of_nonneg_left zero_le_one)

theorem top_lower (hN : 0 < N) (hu : 0 < u) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    steps N * Real.exp (2*(u*m)*t - u*N*m^2) ≤
      shortFactor u m * (Real.exp (u*(t*(t+1))/N)*span N (t+1)) := by
  have hs : 1 ≤ (steps N:ℝ) := by simp [steps]
  have hh : 1 ≤ shortFactor u m := le_add_of_nonneg_right (by positivity)
  rw [span,max_eq_left (by linarith only [ht])]
  obtain he|he := le_total (t+1) (steps N:ℝ)
  · apply le_trans (short_bound hN hu hm (show t ≤ (steps N:ℝ) by linarith))
    apply le_mul_of_one_le_right (zero_le_one.trans hh)
    rw [min_eq_left he]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by positivity))
      (by linarith only [ht])
  rw [min_eq_right he,mul_comm (Real.exp _)]
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hh)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [le_div_iff₀ (show (0:ℝ) < N by positivity)]
  linarith only [mul_nonneg hu.le (sq_nonneg (t-m*N)),mul_nonneg hu.le ht]

def lowerFactor (u v m : ℝ) := shortFactor u m * Real.exp (4*v) / (1-Real.exp (-(2*(u*m))))

theorem decay (hu : 0 < u) (hm : 0 < m) : 0 < 1-Real.exp (-(2*(u*m))) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by exact neg_lt_zero.mpr (by positivity)))

theorem lowerFactor_pos (hu : 0 < u) (v : ℝ) (hm : 0 < m) : 0 < lowerFactor u v m :=
  div_pos (mul_pos (by unfold shortFactor; positivity) (Real.exp_pos _)) (decay hu hm)

theorem total_lower (s : QuarticThermal.Levels (casimir N) K) (hN : 0 < N)
    (hu : 0 < u) (hm : 0 < m) (hv : 0 ≤ v) :
    Real.exp (N*pressure u m)*(steps N:ℝ) ≤ total s u v * lowerFactor u v m := by
  let F := fun t : ℝ => steps N * Real.exp (2*(u*m)*t - u*N*m^2)
  let A := fun i => if s.r i = 0 then Real.exp (u*s.E i/N)*span N (s.m i+1) else 0
  have hA : ∀ i, 0 ≤ A i := by
    intro i
    unfold A span
    split
    · exact mul_nonneg (Real.exp_pos _).le (le_min (le_max_right _ _) (steps_pos _).le)
    exact le_rfl
  have hh := sum_along s.d (fun i => F (s.m i-1)) (fun i => F (s.m i))
    (fun i => shortFactor u m*A i)
    (fun _ => by unfold F; positivity) (fun _ => by unfold F; positivity)
    (fun i => mul_nonneg (by unfold shortFactor; positivity) (hA i))
    (fun i j h => by rw [s.d.normalize.step i j h,add_sub_cancel_right])
    (fun i hi => by
      have ht := (level_expval _ _ _ (s.B.norm_eq_one i) (s.hE i)).symm.trans (s.casimir i)
      have he : s.E i = s.m i*(s.m i+1) := by nlinarith only [ht,hi]
      simp only [A,hi,↓reduceIte,he]
      exact top_lower hN hu hm (by linarith only [hi,s.d.col_nonneg i]))
  have hf (t : ℝ) : F t - F (t-1) =
      (1-Real.exp (-(2*(u*m)))) * ((steps N:ℝ)*Real.exp (-(u*N*m^2))) *
        Real.exp (2*(u*m)*t) := by
    unfold F
    rw [show 2*(u*m)*(t-1) - u*N*m^2 =
      -(2*(u*m)) + (2*(u*m)*t - u*N*m^2) by ring,Real.exp_add,sub_eq_add_neg _ (u*N*m^2),
      Real.exp_add]
    ring
  simp_rw [hf] at hh
  rw [←Finset.mul_sum,field_trace,←Finset.mul_sum] at hh
  have h := hh.trans (mul_le_mul_of_nonneg_left (ladder_lower s hN u hv)
    (by unfold shortFactor; positivity))
  rw [lowerFactor,←mul_div_assoc,le_div_iff₀ (decay hu hm)]
  convert h using 1
  · rw [pressure,show (N:ℝ)*(Real.log (2*Real.cosh (u*m))-u*m^2) =
      -(u*N*m^2)+N*Real.log (2*Real.cosh (u*m)) by ring,Real.exp_add]
    ring
  ring

theorem reference_lower (hN : 0 < N) (hu : 0 < β*J/2) (hm : 0 < m) (hv : 0 ≤ β*a/2) :
    N*pressure (β*J/2) m + Real.log (steps N) ≤ logZ (reference N J a) β +
      Real.log (lowerFactor (β*J/2) (β*a/2) m) := by
  obtain ⟨s⟩ := QuarticThermal.levels (Rotational.total_spin N)
    (Rotational.total_spin N) (Commute.refl _)
  have hs := steps_pos N
  rw [total_log s,←Real.log_exp (N*pressure _ _),←Real.log_mul (by positivity)
    (by positivity),←Real.log_mul (total_pos _ _ _).ne' (lowerFactor_pos hu _ hm).ne']
  exact Real.log_le_log (by positivity) (total_lower s hN hu hm hv)

end Squeezing.ProductEnergy
