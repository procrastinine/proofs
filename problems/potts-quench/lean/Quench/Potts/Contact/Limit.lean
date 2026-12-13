module

public import Quench.Potts.Contact.Block

/-!
# Limits of the normalized moments at comparable periods
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

open SpinTorus Three Three.Magnetic FK
open scoped Classical

variable {n m j : ℕ} {α γ δ K U c c₀ p q σ : ℝ} {N : ℕ → ℕ} {f : Colour → ℝ}

local notation "η" => (4/15:ℝ)
local notation "γ₀" => (26/25:ℝ)
local notation "ρ" => (29/30:ℝ)
local notation "κ" => (58/75:ℝ)
local notation "k" => (4/3:ℝ)

namespace Data

variable (h : Data f N U)
include h

theorem block_bound (hp : 0 < p) (hpq : p < q) (hq : q < 2*p)
    (hk : ∀ᶠ i in atTop, ceiling f γ₀ (width p (N i)) ≤ K * ceiling f γ₀ (N i)) :
    ∀ᶠ z in family, block f N p q z ≤ cost*U*p^η*K := by
  have hc : 0 ≤ cost*U*p^η := mul_nonneg (mul_nonneg cost_pos.le h.positive.le)
    (Real.rpow_nonneg hp.le _)
  refine (h.block_upper hp hpq hq).and
    (eventually_family (P := fun z =>
      ceiling f γ₀ (width p (N z.2)) / ceiling f γ₀ (N z.2) ≤ K)
      (.of_forall fun _ => (hk.and h.weight).mono fun _ hi =>
        (div_le_iff₀ hi.2).mpr hi.1)) |>.mono fun _ hi =>
      hi.1.trans (mul_le_mul_of_nonneg_left hi.2 hc)

theorem converges (hp : 0 < p) (hpq : p < q) (hq : q < 2*p) :
    Tendsto (block f N p q) family (𝓝 (limit f N p q)) := by
  obtain ⟨K,_,hk⟩ := ceilings f h.sizes hp
  obtain ⟨x,_,hx⟩ := Three.Spectral.compact_real (f := family)
    (u := block f N p q) ((h.block_nonneg p q).and (h.block_bound hp hpq hq hk))
  rwa [limit,hx.limUnder_eq]

theorem limit_pos (hp : 0 < p) (hpq : p < q) (hq : q < 2*p) :
    0 ≤ limit f N p q :=
  ge_of_tendsto (h.converges hp hpq hq) (h.block_nonneg p q)

/-- An upper estimate at a larger reference length m. The comparison
is by the maximum defining the normalization. -/
theorem limit_upper (hp : 0 < p) (hpq : p < q) (hq : q < 2*p)
    {M : ℕ → ℕ} (hm : Ratio atTop M N σ) (hσ : 0 < σ)
    (hl : ∀ᶠ i in atTop, width p (N i) ≤ M i)
    (hk : ∀ᶠ i in atTop, ceiling f γ₀ (M i) ≤ K * ceiling f γ₀ (N i)) :
    limit f N p q ≤ cost*U*p^η*((σ/p)^γ₀*K) := by
  let V (z : ℝ × ℕ) := ((M z.2:ℝ)/width p (N z.2))^γ₀
  have ht : Tendsto V family (𝓝 ((σ/p)^γ₀)) := by
    have hr := hm.scale (width_ratio h.sizes hp) hp h.sizes
    unfold Ratio at hr
    have h₀ := hr.rpow_const (p := γ₀) (.inl (by positivity))
    exact fun _ h' => eventually_family (.of_forall fun _ => h₀.eventually h')
  have hc := h.converges hp hpq hq
  refine le_of_tendsto_of_tendsto hc ((ht.mul_const K).const_mul (cost*U*p^η)) ?_
  have hg : ∀ᶠ z in family, ceiling f γ₀ (width p (N z.2)) / ceiling f γ₀ (N z.2) ≤ V z*K := by
    apply eventually_family
    refine .of_forall fun δ => ?_
    filter_upwards [hl,hk,h.weight,(width_large h.sizes hp).eventually (eventually_gt_atTop 0)]
      with i hi hK hi' hw
    rw [div_le_iff₀ hi',mul_assoc (V _)]
    exact (ceiling_compare f γ₀ hw hi).trans (mul_le_mul_of_nonneg_left hK (by positivity))
  exact ((h.block_upper hp hpq hq).and hg).mono fun _ hi =>
    hi.1.trans (mul_le_mul_of_nonneg_left hi.2 (mul_nonneg
      (mul_nonneg cost_pos.le h.positive.le) (rpow_nonneg hp.le _)))

theorem small (hp : 0 < p) (hp' : p ≤ 1) (hpq : p < q) (hq : q < 2*p) :
    limit f N p q ≤ cost*U*(1/p)^κ := by
  have hr : Ratio atTop N N 1 := by
    simpa only [width_one] using width_ratio h.sizes one_pos
  have ht := h.limit_upper hp hpq hq hr one_pos
    (.of_forall fun i => (width_le hp' _).trans_eq (width_one _))
    (K := 1) (by simp)
  refine ht.trans_eq ?_
  rw [one_div,inv_rpow hp.le,inv_rpow hp.le,mul_one,mul_assoc,← rpow_neg hp.le,
    ← rpow_add hp,← rpow_neg hp.le]
  norm_num

theorem start (ha : 0 < α) (hs : anchor f N α c) : c ≤ limit f N α (α*k) := by
  refine ge_of_tendsto (h.converges ha (by linarith) (by linarith)) ?_
  apply eventually_family
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos ha))]
    with δ hδ hd
  have hδ' : 0 < δ := hδ
  filter_upwards [hs δ ⟨hδ,hd⟩,h.weight] with i hi hw
  have ht := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ δ^η / ceiling f γ₀ (N i) by positivity)
  refine le_trans (le_of_eq ?_) ht
  rw [rpow_neg hδ'.le]
  have h₁ := rpow_pos_of_pos hδ' η
  field_simp

end Data

end Quench.Potts.Contact
end
