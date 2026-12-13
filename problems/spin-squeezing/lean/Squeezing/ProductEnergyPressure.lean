module

public import Squeezing.ProductEnergyMesh
public import Squeezing.LayerPressure
public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section

/-!
# A quadratic drop at the ordered field

The second derivative of the single-site pressure is strictly negative
at its positive maximizer. The second-derivative test applied after
adding a small quadratic gives the local estimate. Uniqueness on the
compact radial interval extends it to the entire mesh.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open Layer.Thermal Filter
open scoped Topology

variable {u m : ℝ}

theorem ordered_curvature (h : Ordered u m) :
    u*(1/Real.cosh (u*m)^2) < 2 := by
  have hp := mul_pos h.positive h.radius
  have hc := Real.cosh_pos (u*m)
  have ht := Real.self_lt_sinh_iff.mpr hp
  have hu : u*m < Real.sinh (u*m)*Real.cosh (u*m) :=
    ht.trans_le (le_mul_of_one_le_right (hp.trans ht).le (Real.one_le_cosh _))
  have he := h.stationary
  rw [Real.tanh_eq_sinh_div_cosh,div_eq_iff hc.ne'] at he
  rw [he] at hu
  have hb : u < 2*Real.cosh (u*m)^2 := by
    apply (mul_lt_mul_iff_left₀ h.radius).mp
    convert hu using 1
    ring
  rw [←mul_div_assoc,mul_one,div_lt_iff₀ (sq_pos_of_pos hc)]
  exact hb

theorem local_drop (h : Ordered u m) :
    ∃ c > 0, ∀ᶠ s in 𝓝 m, pressure u s + c*(s-m)^2 ≤ pressure u m := by
  let a := u*(1/Real.cosh (u*m)^2)
  let c := u*(2-a)/4
  have hp : 0 < c := div_pos (mul_pos h.positive (sub_pos.mpr (ordered_curvature h))) (by norm_num)
  let f s := pressure u s + c*(s-m)^2
  let g s := u*(Real.tanh (u*s)-2*s) + 2*c*(s-m)
  have hd (s) : HasDerivAt f (g s) s := by
    have h₁ := (pressure_derivative u s).add ((((hasDerivAt_id' s).sub_const m).pow 2).const_mul c)
    convert! h₁ using 1
    unfold g
    norm_num
    ring
  have h₂ : HasDerivAt g (u*(a-2)+2*c) m := by
    have hi := hasDerivAt_id' m
    have ht := (tanh_derivative (u*m)).comp m (hi.const_mul u)
    have hv := ((ht.sub (hi.const_mul 2)).const_mul u).add ((hi.sub_const m).const_mul (2*c))
    convert! hv using 1
    unfold a
    ring
  have he : deriv f = g := funext fun s => (hd s).deriv
  have hm : IsLocalMax f m := by
    apply isLocalMax_of_deriv_deriv_neg _ _ (hd m).continuousAt
    · rw [he,h₂.deriv]
      unfold c at hp ⊢
      linarith only [hp]
    rw [he]
    unfold g
    rw [h.stationary]
    ring
  refine ⟨c,hp,?_⟩
  change ∀ᶠ s in 𝓝 m, f s ≤ f m at hm
  simpa only [f,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using hm

def Drop (u m c : ℝ) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, pressure u x + c*(x-m)^2 ≤ pressure u m

theorem pressure_drop (h : Ordered u m) : ∃ c > 0, Drop u m c := by
  obtain ⟨a,ha,hu⟩ := local_drop h
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp hu
  let S := Set.Icc (0:ℝ) 1 ∩ {s | δ ≤ |s-m|}
  have hs : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hc : Continuous (pressure u) :=
    continuous_iff_continuousAt.mpr fun s => (pressure_derivative u s).continuousAt
  have hg : ∃ b > 0, ∀ x ∈ S, pressure u x+b ≤ pressure u m := by
    by_cases hS : S.Nonempty
    · obtain ⟨s,hs',hv⟩ := hs.exists_isMaxOn hS hc.continuousOn
      have hn : s ≠ m := sub_ne_zero.mp (abs_pos.mp (hδ.trans_le hs'.2))
      refine ⟨_,sub_pos.mpr (h.strict hs'.1.1 hn),fun x hx => ?_⟩
      linarith only [show pressure u x ≤ pressure u s from hv hx]
    exact ⟨1,zero_lt_one,fun x hx => False.elim (hS ⟨x,hx⟩)⟩
  obtain ⟨b,hb,hfar⟩ := hg
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro x hx
  by_cases hd : δ ≤ |x-m|
  · have hv : (x-m)^2 ≤ 1 := by
      rw [←sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith only [hx.1,h.bound],by linarith only [hx.2,h.radius]⟩)
    exact le_trans (add_le_add_right (le_trans
      (mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg _))
      (mul_le_of_le_one_right hb.le hv)) _) (hfar x ⟨hx,hd⟩)
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left a b)
    (sq_nonneg _)) _) (hnear (by rwa [Real.dist_eq,←not_le]))

theorem mesh_pressure {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c) (hd : Drop u m c) :
    ∑ i : Fin (steps N), Real.exp (N*pressure u (mesh N i)) ≤
      Real.exp (N*pressure u m)*(8*(1+4/c)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mesh_gaussian hN m hc) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  have hi := mesh_bounds N i
  linarith only [mul_le_mul_of_nonneg_left (hd _ ⟨hi.1,hi.2.le⟩) (Nat.cast_nonneg N)]

end Squeezing.ProductEnergy
