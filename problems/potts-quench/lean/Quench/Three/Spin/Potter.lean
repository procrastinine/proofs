module

public import Quench.Three.Spin.Dyadic

/-!
# Potter estimates for squared spin averages

Comparison with the doublet weight transfers the dyadic inequalities
to the mean square magnetization on every square.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Filter Topology Real SpinTorus FK Spectral RowSpectrum Quench.Potts.Three.Modular

local notation "γ₀" => (26/25:ℝ)
local notation "η₀" => (4/15:ℝ)

variable {f : Colour → ℝ} {p r c C : ℝ} {n m : ℕ}

namespace Potter

def exact (f : Colour → ℝ) (n : ℕ) :=
  if hn : 0 < n then
    have : NeZero n := ⟨hn.ne'⟩
    doubletWeight (Classical.choice (cycle_basis n)).toRowSpectrum f
  else 0

def product (f : Colour → ℝ) (r : ℝ) (n : ℕ) := exact f n * (n:ℝ)^r

def volume (f : Colour → ℝ) (r : ℝ) (n : ℕ) := meanSpin normalization f n * (n:ℝ)^r

theorem dyadic (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (r : ℝ) :
    Tendsto (fun n => product f r (2*n) / product f r n)
      atTop (𝓝 ((2:ℝ)^(r-η₀))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let N := fun i : ℕ => i+1
  let M := fun i : ℕ => 2*(i+1)
  have : ∀ i, NeZero (N i) := fun i => ⟨by unfold N;omega⟩
  have : ∀ i, NeZero (M i) := fun i => ⟨by unfold M;omega⟩
  let S n := Classical.choice (cycle_basis n)
  have hr : Tendsto (fun i => (M i:ℝ) / N i) atTop (𝓝 2) := by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [show M i = 2*N i from rfl,Nat.cast_mul,Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (by positivity)]
  have h := doublet_regular hf hv (N := N) (M := M) (tendsto_add_atTop_nat 1) hr
    (by norm_num) (S := fun i => (S (N i)).toRowSpectrum) (T := fun i => (S (M i)).toRowSpectrum)
    (fun i => (S _).unit) (fun i => (S _).unit)
  rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine (h.const_mul _).congr fun i => ?_
  change _ = product f r (M i) / product f r (N i)
  simp only [product,exact,dite_eq_left (NeZero.pos (M i)),dite_eq_left (NeZero.pos (N i))]
  rw [show ((M i : ℕ):ℝ) = 2*(N i : ℝ) by simp [M,N],
    Real.mul_rpow (by norm_num) (by positivity),← mul_assoc,
    mul_div_mul_right _ _ (by positivity),mul_comm _ ((2:ℝ)^r),mul_div_assoc]

theorem volume_pos (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (r : ℝ) (n : ℕ) (hn : 0 < n) : 0 < volume f r n :=
  mul_pos (mean_pos hf hv hn) (by positivity)

theorem comparison (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (r : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * volume f r n ≤ product f r n ∧ product f r n ≤ C * volume f r n := by
  obtain ⟨c,C,hc,hC,h⟩ := doublet_weight hf hv
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with m hm hm'
  let : NeZero m := ⟨hm'.ne'⟩
  let S := Classical.choice (cycle_basis m)
  have hh := hm S.toRowSpectrum S.unit
  have hp : 0 ≤ (m:ℝ)^r := by positivity
  simp only [volume,product,exact,dite_eq_left hm',← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right hh.1 hp,mul_le_mul_of_nonneg_right hh.2 hp⟩

theorem local_volume (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hr : 0 < r) :
    LocalRatio (volume f r) := by
  obtain ⟨C,hC,h⟩ := all_lengths hf hv
  refine ⟨(2:ℝ)^γ₀*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro m hm he
  obtain h₀ := Contact.bounded_ratio (f := f) (B := 2) hr (by exact_mod_cast he) hn hm
  rw [Nat.cast_ofNat] at h₀
  unfold volume
  refine ((mul_le_mul_of_nonneg_right (mean_le_ceiling f γ₀ hn) (by positivity)).trans h₀).trans ?_
  rw [mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (h _ (hn.trans_le hm))
    (by positivity)).trans_eq (by ring)) (by positivity)

theorem local_product (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hr : 0 < r) :
    LocalRatio (product f r) := by
  obtain ⟨C,hC,h⟩ := local_volume hf hv hr
  obtain ⟨a,b,ha,hb,h'⟩ := comparison hf hv r
  obtain ⟨l,hl⟩ := eventually_atTop.mp h'
  refine ⟨b*C/a,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop l] with n hn hn'
  intro m hm hm'
  refine ((hl n hn').2.trans (mul_le_mul_of_nonneg_left (hn m hm hm') hb.le)).trans ?_
  rw [← mul_assoc,div_mul_eq_mul_div,le_div_iff₀ ha]
  exact (show b*C*volume f r m*a = b*C*(a*volume f r m) by ring).le.trans
    (mul_le_mul_of_nonneg_left (hl m (hn'.trans hm)).1 (by positivity))

end Potter

namespace Potter

theorem Comparable.transfer {F G : ℕ → ℝ} (h : Comparable F)
    (hc : 0 < c) (hC : 0 < C)
    (h' : ∀ᶠ n in atTop, c * G n ≤ F n ∧ F n ≤ C * G n) :
    Comparable G := by
  obtain ⟨D,hD,h⟩ := h
  obtain ⟨l,hl⟩ := eventually_atTop.mp h'
  refine ⟨D*C/c,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop l] with n hn hn'
  intro m hm
  have he := ((hl n hn').1.trans (hn m hm)).trans
    (mul_le_mul_of_nonneg_left (hl m (hn'.trans hm)).2 hD.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c,mul_assoc D]
  exact he

theorem product_pos (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (r : ℝ) :
    ∀ᶠ n in atTop, 0 < product f r n := by
  obtain ⟨_,_,hc,_,h⟩ := comparison hf hv r
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
  exact (mul_pos hc (volume_pos hf hv _ _ hn')).trans_le hn.1

theorem positive_power (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hr : η₀ < r) :
    Comparable (volume f r) := by
  obtain ⟨_,_,hc,hC,h⟩ := comparison hf hv r
  refine ((local_product hf hv ((by norm_num : 0 < η₀).trans hr)).increasing ?_).transfer hc hC h
  have hd : 1 < (2:ℝ)^(r-η₀) := one_lt_rpow (by norm_num) (sub_pos.mpr hr)
  filter_upwards [product_pos hf hv r,(dyadic hf hv r).eventually (lt_mem_nhds hd)] with n hn he
  exact (one_lt_div hn).mp he

theorem negative_power (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hr : 0 < r) (hr' : r < η₀) : Comparable fun n => (volume f r n)⁻¹ := by
  obtain ⟨c,C,hc,hC,h⟩ := comparison hf hv r
  refine ((local_product hf hv hr).decreasing (product_pos hf hv r) ?_).transfer
    (inv_pos.mpr hC) (inv_pos.mpr hc) ?_
  · have hd : (2:ℝ)^(r-η₀) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hr')
    filter_upwards [product_pos hf hv r,(dyadic hf hv r).eventually (gt_mem_nhds hd)] with n hn he
    exact (div_lt_one hn).mp he
  filter_upwards [h,product_pos hf hv r,eventually_gt_atTop 0] with n hn he hn'
  simp only [← mul_inv]
  exact ⟨(inv_le_inv₀ (mul_pos hC (volume_pos hf hv _ _ hn')) he).mpr hn.2,
    (inv_le_inv₀ he (mul_pos hc (volume_pos hf hv _ _ hn'))).mpr hn.1⟩

end Potter

open Potter

theorem potter_upper (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hr : η₀ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 0 < n → n ≤ m →
      meanSpin normalization f n ≤ C*((m:ℝ)/n)^r*meanSpin normalization f m := by
  obtain ⟨C,hC,h⟩ := (positive_power hf hv hr).extend (volume_pos hf hv r)
  refine ⟨C,hC,fun n m hn hm => ?_⟩
  rw [Real.div_rpow (by positivity) (by positivity),← mul_div_assoc,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (h n m hn hm).trans_eq (by unfold volume;ring)

theorem potter_lower (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hr : 0 < r) (hr' : r < η₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 0 < n → n ≤ m →
      meanSpin normalization f m ≤ C*((n:ℝ)/m)^r*meanSpin normalization f n := by
  obtain ⟨C,hC,h⟩ := (negative_power hf hv hr hr').extend
    (fun n hn => inv_pos.mpr (volume_pos hf hv _ n hn))
  refine ⟨C,hC,fun n m hn hm => ?_⟩
  have hm' := hn.trans_le hm
  have he := h n m hn hm
  rw [← one_div,← one_div,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (volume_pos hf hv _ _ hn) (volume_pos hf hv _ _ hm'),one_mul] at he
  rw [Real.div_rpow (by positivity) (by positivity),← mul_div_assoc,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact he.trans_eq (by unfold volume;ring)

end Quench.Potts.Three.Magnetic
