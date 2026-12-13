module

public import Squeezing.GraphEnergyMeanGapGibbs

@[expose] public section

/-!
# A cutoff criterion for a weak spectral gap

If the gap is at least a constant times b⁻⁸, separate bonds stronger
than b⁻³². A total row weight of order b⁻⁵ on those bonds is sufficient.
The remaining row mass also supplies a lower bound on the volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter
open scoped Topology
variable {N : ℕ} {P : Mat N} {b c C M : ℝ}

def heavy (P : Mat N) (b : ℝ) : Mat N :=
  Matrix.of fun i j => if 1/b^32 < P i j then P i j else 0

theorem heavy_apply (P : Mat N) (b : ℝ) (i j : Fin N) :
    heavy P b i j = if 1/b^32 < P i j then P i j else 0 := rfl

theorem heavy_nonneg (P : Mat N) (b : ℝ) (i j : Fin N) : 0 ≤ heavy P b i j := by
  rw [heavy_apply]
  split
  · exact le_trans (by positivity) (by assumption : 1/b^32 < P i j).le
  exact le_rfl

theorem heavy_short (h : Regular P c)
    (hm : ∀ i, ∑ j, heavy P b i j ≤ M) : Short (heavy P b) M := by
  refine ⟨⟨?_,fun i => ?_⟩,heavy_nonneg _ _,fun i => ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    simp only [heavy_apply,h.symm.apply i j]
  · simp_rw [abs_of_nonneg (heavy_nonneg _ _ _ _)]
    exact hm i
  rw [heavy_apply,h.hollow]
  simp

theorem light_bounds (h : Regular P 0) (b : ℝ) (i j : Fin N) :
    0 ≤ (P-heavy P b) i j ∧ (P-heavy P b) i j ≤ 1/b^32 := by
  rw [Matrix.sub_apply,heavy_apply]
  split
  · rw [sub_self]
    exact ⟨le_rfl,by positivity⟩
  rw [sub_zero]
  exact ⟨h.nonneg le_rfl _ _,le_of_not_gt (by assumption)⟩

theorem light_frob (h : Regular P 0) (b : ℝ) :
    frob (P-heavy P b) ≤ N*(1/b^32) := by
  have hx (i j) : ((P-heavy P b) i j)^2 ≤ P i j * (1/b^32) := by
    obtain ⟨hl,hu⟩ := light_bounds h b i j
    rw [sq]
    exact mul_le_mul (sub_le_self _ (heavy_nonneg _ _ _ _)) hu hl (h.nonneg le_rfl _ _)
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => hx i j
  simpa only [←Finset.sum_mul,h.rows,one_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,frob] using hh

theorem light_volume (h : Regular P 0) (hn : 0 < N)
    (hm : ∀ i, ∑ j, heavy P b i j ≤ M) (hM : M ≤ 1/2) :
    1 ≤ 2*N*(1/b^32) := by
  let i : Fin N := ⟨0,hn⟩
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun j _ => (light_bounds h b i j).2
  simp only [Matrix.sub_apply,Finset.sum_sub_distrib,h.rows,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at ht
  linarith only [hm i,hM,ht]

theorem cutoff_error (h : Regular P 0) (hn : 0 < N) (hb : 0 < b) (hc : 0 < c)
    (hm : ∀ i, ∑ j, heavy P b i j ≤ M) (hM : M ≤ 1/2) :
    longRatio P (heavy P b) (c/b^8) ≤ (3/c^3)/b^8 := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hh : frob (P-heavy P b)+1 ≤ 3*N*(1/b^32) := by
    linarith only [light_frob h b,light_volume h hn hm hM]
  unfold longRatio
  apply (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ N*(c/b^8)^3)).trans_eq
  field_simp

theorem WeakGap.of_threshold {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hb : Tendsto b atTop atTop)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hr : ∀ᶠ k in atTop, Regular (P k) (c/(b k)^8))
    (hs : ∀ᶠ k in atTop, ∀ i, ∑ j, heavy (P k) (b k) i j ≤ C/(b k)^5) :
    WeakGap P (fun k => heavy (P k) (b k)) (fun k => c/(b k)^8) (fun k => C/(b k)^5) := by
  have ht (a : ℝ) {r : ℕ} (h : r ≠ 0) :
      Tendsto (fun k => a/(b k)^r) atTop (𝓝 0) :=
    ((tendsto_pow_atTop h).comp hb).const_div_atTop a
  have he := hb.eventually (eventually_gt_atTop 0)
  have hN := hn.eventually (eventually_gt_atTop 0)
  refine ⟨hn,?_,?_,?_⟩
  · filter_upwards [hN,he,hr,hs,(ht c (by decide : 8 ≠ 0)).eventually_lt_const one_pos]
      with k hk h hp hx hu
    exact ⟨zero_regular hp (by positivity),pointwise_gap hp hk,by positivity,hu.le,
      heavy_short hp hx,by positivity⟩
  · apply (ht (C^2/c) (by decide : 2 ≠ 0)).congr'
    filter_upwards [he] with k hk
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht (3/c^3) (by decide : 8 ≠ 0))
  · filter_upwards [he] with k hk
    unfold longRatio
    exact div_nonneg (add_nonneg (frob_nonneg _) zero_le_one) (by positivity)
  filter_upwards [hN,he,hr,hs,
    (ht C (by decide : 5 ≠ 0)).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with k hn hb hr hs hu
  exact cutoff_error (zero_regular hr (by positivity)) hn hb hc hs hu.le

theorem Diffuse.weakGap {n : ℕ → ℕ} {P : ∀ k, Mat (n k)}
    (g : Diffuse P c) (hc : 0 < c) (hc' : c ≤ 1) :
    WeakGap P (fun _ => 0) (fun _ => c) (fun _ => 0) := by
  refine ⟨g.growing,?_,?_,?_⟩
  · filter_upwards [g.regular,g.gap] with k hr hg
    refine ⟨hr,hg,hc,hc',?_,le_rfl⟩
    exact ⟨⟨Matrix.isSymm_zero,fun _ => by simp⟩,fun _ _ => le_rfl,fun _ => rfl⟩
  · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div]
    exact tendsto_const_nhds
  have hh := (g.small.add (g.sizes.const_div_atTop 1)).div_const (c^3)
  simpa only [longRatio,sub_zero,zero_add,zero_div,←add_div,←div_div_eq_mul_div,
    div_mul_eq_div_div] using hh

end Squeezing.GraphEnergy.MeanField
