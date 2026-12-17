module

public import Kpz.ThermalHierarchy.Regular
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A finite polynomial in the boost

For each n we use only the next n+2 conserved flows. Along the truncated
exponential of the shift the derivative of the potential comes entirely
from the last omitted term. We use one endpoint of this curve and the
base point to form a shrinking chord.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset
open scoped ContDiff

namespace Kpz.ThermalHierarchy.Orbit

def iterate (x : Flows) (j : ℕ) := (shift ^ j) x

@[simp] lemma first (x : Flows) : iterate x 0 = x := by simp [iterate]

lemma next (x : Flows) (j : ℕ) : iterate x (j+1) = shift (iterate x j) := by
  simp [iterate,pow_succ']

def span (x : Flows) (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] Flows where
  toFun u := ∑ i, u i • iterate x (i.val+1)
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t a := by simp [Finset.smul_sum,smul_smul]

theorem span_eq (x : Flows) (n : ℕ) (p : ℕ → ℝ) :
    span x n (fun i => p i) = ∑ j ∈ range (n+1), p j • iterate x (j+1) :=
  Fin.sum_univ_eq_sum_range (fun j => p j • iterate x (j+1)) _

theorem shifted (x : Flows) (n : ℕ) (u : Fin (n+1) → ℝ) :
    ∃ y, span x n u = shift y := by
  refine ⟨∑ i, u i • iterate x i,?_⟩
  simp only [span, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,next]

def chord (n : ℕ) (t : ℝ) (i : Fin (n+1)) : ℝ := t^i.val / (i.val+1).factorial

def p (n : ℕ) (t : ℝ) := t • chord n t

def q (n : ℕ) (t : ℝ) (i : Fin (n+1)) : ℝ := t^i.val / i.val.factorial

theorem p_eq (n : ℕ) (t : ℝ) : p n t =
    (fun i : Fin (n+1) => t^(i.val+1)/(i.val+1).factorial) := by
  ext i
  simp only [p,chord,Pi.smul_apply,smul_eq_mul,pow_succ]
  ring

theorem smooth (n : ℕ) : ContDiff ℝ ∞ (chord n) := by
  rw [contDiff_pi]
  intro i
  unfold chord
  fun_prop

theorem derivative (n : ℕ) (t : ℝ) : HasDerivAt (p n) (q n t) t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [p_eq,q]
  have h := ((hasDerivAt_id' t).pow (i.val+1)).div_const ((i.val+1).factorial:ℝ)
  simp only [Nat.add_sub_cancel,mul_one,Nat.factorial_succ,Nat.cast_mul] at h
  rw [mul_div_mul_left _ _ (by positivity : ((i.val+1:ℕ):ℝ) ≠ 0)] at h
  simpa only [Pi.pow_apply,Nat.factorial_succ,Nat.cast_mul] using h

theorem initial (x : Flows) (n : ℕ) : span x n (chord n 0) = shift x := by
  unfold chord
  rw [span_eq x n (fun j => 0^j / (j+1).factorial),sum_range_succ']
  simp [next]

theorem truncation (x : Flows) (n : ℕ) (t : ℝ) :
    shift (x + span x n (p n t)) = span x n (q n t) +
      (t^(n+1)/(n+1).factorial) • iterate x (n+2) := by
  rw [p_eq,map_add,span_eq x n (fun j => t^(j+1)/(j+1).factorial),map_sum]
  simp only [map_smul,← next]
  unfold q
  rw [span_eq x n (fun j => t^j/j.factorial),← sum_range_succ
    (fun j => (t^j/j.factorial) • iterate x (j+1)),sum_range_succ' _ (n+1)]
  rw [add_comm (shift x)]
  simp [next]

variable {M : Flows → ℝ} (R : Regular M)

def position (x : Flows) (n : ℕ) (t : ℝ) := x + span x n (p n t)

lemma at_zero (x : Flows) (n : ℕ) : position x n 0 = x := by simp [position,p]

include R

lemma continuous_direction (x d : Flows) (n : ℕ) :
    Continuous (fun t => direction M (position x n t) d) := by
  let L : ((Fin (n+1) → ℝ) × ℝ) →ₗ[ℝ] Flows :=
    { toFun := fun z => span x n z.1 + z.2 • d
      map_add' := fun a b => by simp [add_smul,add_add_add_comm]
      map_smul' := fun a b => by simp [smul_add,smul_smul] }
  let F (z : ℝ × ℝ) := M (position x n z.1 + z.2 • d)
  have hp : ContDiff ℝ ∞ (p n) := contDiff_id.smul (smooth n)
  have hf : ContDiff ℝ ∞ F := by
    have hh := (R L x).comp₂ (hp.comp (contDiff_fst (F := ℝ))) contDiff_snd
    simpa only [F,L,position,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,add_assoc] using hh
  have he := ((smooth_partial hf 1).continuous.comp
    (continuous_id.prodMk (continuous_const (y := (0:ℝ)))))
  simpa only [direction,Function.comp_def,iteratedDeriv_one,id_eq,F] using he

variable (hb : ∀ y, direction M y (shift y) = 0)
include hb

lemma position_deriv (x : Flows) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => M (position x n u))
      (t^(n+1) * (- direction M (position x n t) (iterate x (n+2)) / (n+1).factorial)) t := by
  have hd := R.curve (span x n) x (derivative n t)
  have he := hb (position x n t)
  conv at he => lhs; arg 3; unfold position; rw [truncation]
  rw [R.add,R.scale] at he
  rw [show t^(n+1) * (- direction M (position x n t) (iterate x (n+2)) / (n+1).factorial) =
      direction M (position x n t) (span x n (q n t)) by
      rw [eq_neg_of_add_eq_zero_left he]; ring]
  exact hd

lemma small (x : Flows) (n : ℕ) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, |M (position x n t) - M x| ≤ B*t^(n+1) := by
  let g := fun y => -direction M (position x n y) (iterate x (n+2)) / (n+1).factorial
  let B := |g 0| + 1
  have hB : 0 < B := by unfold B; positivity
  have hc : Continuous g := (continuous_direction R x _ n).neg.div_const _
  have ha : ∀ᶠ s : ℝ in 𝓝 0, |g s| < B :=
    hc.abs.continuousAt (gt_mem_nhds (by unfold B; linarith : |g 0| < B))
  obtain ⟨ε,hε,hg⟩ := Metric.mem_nhds_iff.mp ha
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)
  have hf : Differentiable ℝ (fun u => M (position x n u)) :=
    fun s => (position_deriv R hb x n s).differentiableAt
  refine ⟨B,?_⟩
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [ht,self_mem_nhdsWithin,hu] with t h1 h2 h3
  have hpos : 0 < t := h2
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope _ hpos hf.continuous.continuousOn hf.differentiableOn
  have hs' : |g s| < B :=
    hg (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs.1]; exact hs.2.trans h1)
  rw [(position_deriv R hb x n s).deriv,at_zero,sub_zero,eq_div_iff hpos.ne'] at he
  rw [← he,abs_mul,abs_mul,abs_of_pos hpos,abs_of_pos (pow_pos hs.1 _)]
  change s^(n+1) * |g s| * t ≤ _
  calc
    _ ≤ t^(n+1) * B * 1 := by
      have := hs.1
      gcongr
      exact hs.2.le
    _ = _ := by ring

theorem no_stationary (pM : CutPotential M) {x : Flows} (hx : x ≠ 0) :
    ∃ d, direction M x (shift d) ≠ 0 := by
  by_contra! h
  have hmin (d : Flows) (s : ℝ) : M x ≤ M (x + s • shift d) := by
    have h1 := tangent (pM.line x (shift d)) (pM.line_diff x (shift d) 0) s
    simpa only [zero_smul,add_zero,show deriv (fun t : ℝ => M (x + t • shift d)) 0 = 0
      from h d,zero_mul] using h1
  have hf : (fun s : ℝ => M (x + s • shift x) - M x) = fun _ => 0 := by
    refine chord_flat ((pM.analytic x (shift x)).sub analyticOnNhd_const) ?_
    intro n
    obtain ⟨B,hB⟩ := small R hb x n
    let F (z : ℝ × ℝ) := M (x + z.2 • span x n (chord n z.1)) - M x
    refine ⟨F,B,?_,?_,?_⟩
    · have hs := (R (span x n) x).comp ((contDiff_snd (E := ℝ) (F := ℝ)).smul ((smooth n).comp contDiff_fst))
      change ContDiff ℝ ∞ (fun z : ℝ × ℝ => M (x + span x n (z.2 • chord n z.1))) at hs
      simpa only [F,map_smul] using hs.sub (contDiff_const (c := M x))
    · intro s
      simp only [F,initial]
    filter_upwards [hB,self_mem_nhdsWithin] with t ht hp s hs
    have ht' : 0 < t := hp
    let a := s/t
    have ha : 0 ≤ a := div_nonneg hs.1 ht'.le
    have hu : a ≤ 1 := (div_le_one ht').mpr hs.2
    obtain ⟨d,hd⟩ := shifted x n (chord n t)
    have he : position x n t = x + t • shift d := by rw [position,p,map_smul,hd]
    have hm := hmin d t
    rw [he,abs_of_nonneg (sub_nonneg.mpr hm)] at ht
    have hj := (pM.line x (shift d)).2 (Set.mem_univ t) (Set.mem_univ 0)
      ha (sub_nonneg.mpr hu) (show a + (1-a) = 1 by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,zero_smul,show a*t = s from div_mul_cancel₀ _ ht'.ne'] at hj
    rw [show F (t,s) = M (x + s • shift d) - M x by simp only [F,hd],
      abs_of_nonneg (sub_nonneg.mpr (hmin d s))]
    linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hm)]
  have hd : shift x ≠ 0 := fun h0 => hx (shift_injective (h0.trans (map_zero shift).symm))
  have he : (fun t : ℝ => M (x + t • shift x)) = fun _ => M x :=
    funext fun t => sub_eq_zero.mp (congrFun hf t)
  apply pM.not_affine hd x 0
  rw [he]
  ext t
  simp

end Kpz.ThermalHierarchy.Orbit
