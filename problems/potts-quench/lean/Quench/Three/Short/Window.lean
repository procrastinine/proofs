module

public import Quench.Three.Short.Vacuum
public import Quench.Three.Line.Normalize

/-!
# The contact estimate at the physical temperature

The angular average on a long square cylinder estimates a single
static quantum coefficient. The length cut used to compare transfer
operators is only auxiliary and the error is uniform in the actual
spatial circumference.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open SpinTorus FK Spectral Real
open scoped Classical

variable {f : Colour → ℝ} {N m n j : ℕ} {u a C : ℝ}

open RowSpectrum Modular Window


theorem Window.cost_le (n j : ℕ) : cost n j ≤ (n:ℝ)^(-(79/80:ℝ)) := by
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))

theorem Window.cut_site (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, |velocity ell*β-n| ≤ 1 →
      ∀ L, circumference n ≤ L → ∀ (e : ℝ) (j : ℤ),
        |Spatial.cutMode e β f 0 L j - (Spatial.lineMode e β f 0 j.natAbs).re| ≤
          K * (n:ℝ)^(-(79/80:ℝ)) := by
  obtain ⟨A,hA,h⟩ := thermal_test (d := 1/4) (by norm_num) (by linarith [pi_gt_three])
  refine ⟨8*exp (1/4*A),by positivity,?_⟩
  filter_upwards [late h,log_length A,eventually_gt_atTop 0] with n he ha hn
  intro β ht L hl e j
  obtain ⟨hβ,m,hm,h₁,h₂⟩ := he β ht
  have hx (j) := ((h₂ e).2 j).trans (mul_le_mul_of_nonneg_left
    (block_decay hn hβ ht j) (exp_pos _).le)
  refine (cut_compare hf hv hn hβ e hm (h₂ e).1
    (spatial_block hn ht hA ha h₁ hl) hl hx (exp_pos _) 0 j).trans ?_
  exact mul_le_mul_of_nonneg_left (cost_le _ _) (by positivity)

theorem Window.site_error (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : RowSpectrum Colour n),
      S.Orthonormal → ∀ β : ℝ, |velocity ell*β-n| ≤ 1 →
      ∀ L, 2*n ≤ L → ∀ (e : ℝ) (j : ℕ), j < n →
        let m := min L (circumference n)
        2*n ≤ m ∧ |(Spatial.timeMode e β f 0 j L).re -
          S.squareMode ell f 0 j (m-j) / S.squareSize ell m| ≤
            K * (n:ℝ)^(-(79/80:ℝ)) := by
  obtain ⟨K,hK,h⟩ := cut_site hf hv
  have hw := (wide (tendsto_id : Tendsto (fun i : ℕ => i) atTop atTop)).eventually (eventually_ge_atTop 2)
  refine ⟨2*K+1,by positivity,?_⟩
  filter_upwards [h,hw,Period.discrete 0,Window.size,late (eventually_ge_atTop 0)]
    with n h₁ h₂ h₃ h₄ h₅
  intro _ S ho β ht L hl e j hj
  have hn := NeZero.pos n
  change 2 ≤ (circumference n:ℝ)/n at h₂
  rw [le_div_iff₀ (by positivity)] at h₂
  have h₀ : 2*n ≤ circumference n := by exact_mod_cast h₂
  let m := min L (circumference n)
  have hm : 2*n ≤ m := le_min hl h₀
  refine ⟨hm,?_⟩
  have ha : (m:ℝ) ≤ 65*n*log n :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans h₄.2
  have hb := (h₃ S ho m (by omega) ha β (h₅ β ht) ht e f hv j).trans (cost_le _ _)
  have hc : |Spatial.cutMode e β f 0 L j - Spatial.cutMode e β f 0 m j| ≤
      2*K*(n:ℝ)^(-(79/80:ℝ)) := by
    rcases le_total L (circumference n) with hL|hL
    · rw [show m=L from min_eq_left hL,sub_self,abs_zero]
      positivity
    rw [show m=circumference n from min_eq_right hL]
    refine (abs_sub_le _ (Spatial.lineMode e β f 0 (j:ℤ).natAbs).re _).trans ?_
    rw [abs_sub_comm (Spatial.lineMode e β f 0 (j:ℤ).natAbs).re]
    linarith [h₁ β ht _ hL e j,h₁ β ht _ le_rfl e j]
  have hd := (abs_sub_le (Spatial.cutMode e β f 0 L j)
    (Spatial.cutMode e β f 0 m j) (Period.observed S f 0 m j)).trans (add_le_add hc hb)
  rw [Spatial.cutMode,ite_eq_left (show Spatial.included L j by unfold Spatial.included;omega),
    Period.observed,ite_eq_left (show Spatial.included m j by unfold Spatial.included;omega),
    Int.natAbs_natCast] at hd
  exact hd.trans_eq (by ring)

theorem RowModulus.temperature (r : RowModulus f a C) (hC : 0 < C)
    (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : RowSpectrum Colour n),
      S.Orthonormal → ∀ β : ℝ, |velocity ell*β-n| ≤ 1 →
      ∀ L, 2*n ≤ L → ∀ (e : ℝ) (j : ℕ), j < n →
        |(Spatial.timeMode e β f 0 j L).re - vacuumMode S f 0 j| ≤
          K * (n:ℝ)^(-(79/80:ℝ)) + D * Period.aspect n (min L (circumference n)) *
            meanSpin normalization f n := by
  obtain ⟨K,hK,h⟩ := site_error hf hv
  obtain ⟨U,hu,h'⟩ := central_size
  refine ⟨K,(1+U)*C,hK,by positivity,?_⟩
  filter_upwards [h,h',square_gap,growth_ge] with n he hs hg hG
  intro _ S ho β ht L hl e j hj
  obtain ⟨hm,hb⟩ := he S ho β ht L hl e j hj
  exact (abs_sub_le _ _ _).trans (add_le_add hb
    (r.finite (hg S) ho hf hG (hs S) hm (by omega : 2*j ≤ min L (circumference n))))

end Quench.Potts.Three.Magnetic
end
