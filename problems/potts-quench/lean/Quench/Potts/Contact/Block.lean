module

public import Quench.Potts.Contact.Ceiling

/-!
# Spin measurements in the two successive limits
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

/-- At each fixed block fraction the bound holds uniformly once the
circumference is large. -/
def Short (f : Colour → ℝ) (U : ℝ) :=
  ∀ z ∈ Set.Ioc (0:ℝ) 1, ∀ L J : ℕ → ℕ, Tendsto L atTop atTop →
    Ratio atTop J L z → (∀ᶠ i in atTop, J i ≤ L i) →
    ∀ᶠ i in atTop, moment normalization f (L i) (L i) (J i) ≤
      U * z^(-η) * ceiling f γ₀ (L i)

def anchor (f : Colour → ℝ) (N : ℕ → ℕ) (α c : ℝ) :=
  ∀ δ ∈ Set.Ioo (0:ℝ) (α/2), ∀ᶠ i in atTop,
    c * δ^(-η) * ceiling f γ₀ (N i) ≤ moment normalization f
      (width α (N i)) (width (α*k) (N i)) (width δ (N i))

/-- A fixed orientation and two lengths measured relative to N.
The coordinate z.1 is the block fraction and z.2 the sequence index. -/
def block (f : Colour → ℝ) (N : ℕ → ℕ) (p q : ℝ) (z : ℝ × ℕ) :=
  z.1^η / ceiling f γ₀ (N z.2) * moment normalization f
    (width p (N z.2)) (width q (N z.2)) (width z.1 (N z.2))

def limit (f : Colour → ℝ) (N : ℕ → ℕ) (p q : ℝ) :=
  limUnder (family : Filter (ℝ × ℕ)) (block f N p q)

def cost := exp (penalty Colour*2)

theorem cost_pos : 0 < cost := exp_pos _

/-- No uniform approximation in the shrinking block fraction is needed. -/
structure Data (f : Colour → ℝ) (N : ℕ → ℕ) (U : ℝ) : Prop where
  centred : (∑ i, f i) = 0
  unit : spinVariance f = 1
  sizes : Tendsto N atTop atTop
  positive : 0 < U
  upper : Short f U

namespace Data

variable (h : Data f N U)
include h

theorem weight : ∀ᶠ i in atTop, 0 < ceiling f γ₀ (N i) :=
  (h.sizes.eventually (eventually_gt_atTop 0)).mono fun _ hi =>
    ceiling_pos h.centred h.unit _ hi

theorem block_nonneg (p q : ℝ) : ∀ᶠ z in family, 0 ≤ block f N p q z := by
  apply eventually_family
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  filter_upwards [h.weight] with i hi
  exact mul_nonneg (div_nonneg (rpow_nonneg (le_of_lt hδ) _) hi.le)
    (moment_nonneg calibrated _ _ _ _)

theorem block_upper (hp : 0 < p) (hpq : p < q) (hq : q < 2*p) :
    ∀ᶠ z in family, block f N p q z ≤
      cost * U * p^η * (ceiling f γ₀ (width p (N z.2)) / ceiling f γ₀ (N z.2)) := by
  have hl := width_large h.sizes hp
  have hq' := hp.trans hpq
  have ht := width_relative h.sizes hq' hp
  have he : q/p < 2 := (div_lt_iff₀ hp).mpr hq
  apply eventually_family
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
    with δ hδ hd
  have hδ' : 0 < δ := hδ
  have hd' : δ < p := hd
  have hu := h.upper (δ/p) ⟨div_pos hδ' hp, (div_le_one hp).mpr hd'.le⟩ _ _ hl
    (width_relative h.sizes hδ' hp) (.of_forall fun _ => width_le hd'.le _)
  filter_upwards [hu,h.weight,(width_large h.sizes hδ').eventually (eventually_gt_atTop 0),
    (show Tendsto _ _ _ from ht).eventually (ge_mem_nhds he)] with i hi hi' hj hr
  have hx := moment_shorten calibrated f hj (width_le hd'.le _) (width_le hpq.le _)
  have hc : exp (penalty Colour*width q (N i)/width p (N i)) ≤ cost := by
    rw [cost,exp_le_exp,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hr (penalty_nonneg _)
  have hs := hx.trans (mul_le_mul hc hi (moment_nonneg calibrated _ _ _ _) cost_pos.le)
  refine le_trans (mul_le_mul_of_nonneg_left hs
    (div_nonneg (rpow_nonneg hδ'.le η) hi'.le)) (le_of_eq ?_)
  rw [rpow_neg (by positivity : 0 ≤ δ/p),div_rpow hδ'.le hp.le]
  have ha := rpow_pos_of_pos hδ' η
  field_simp

end Data

end Quench.Potts.Contact
end
