module

public import Quench.Potts.Contact.Ceiling
public import Quench.Potts.Torus.SquareLengthen
public import Quench.Potts.Torus.SquareRestrict

/-!
# The spin at an intermediate size cannot collapse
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

variable {B t : ℕ}

theorem lower_stretch (hK : 0 < K) (hc : 0 < c) (t : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ n m j p : ℕ, 0 < p → j ≤ n → n ≤ m → m-j ≤ (n-j)*t →
      ∀ A : ℝ, 0 ≤ A → moment normalization f p j j ≤ K*A →
      c*A ≤ moment normalization f p n j → d*A ≤ moment normalization f p m j := by
  let ε := min 1 (c/(2*K))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := min_le_left _ _
  have hx := (le_div_iff₀ (by positivity : 0 < 2*K)).mp
    (show ε ≤ c/(2*K) from min_le_right _ _)
  refine ⟨ε^t * c/2,by positivity,?_⟩
  intro n m j p hp hj hm hb A ha hl hn
  have h := moment_lengthen calibrated f hp hj hm hb he he'
  have h₁ := mul_le_mul_of_nonneg_left hn (pow_nonneg he.le t)
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ ε^t*ε by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hx (show 0 ≤ ε^t*A by positivity)
  linarith only [h,h₁,h₂,h₃]

theorem upper_stretch (B : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n p : ℕ, 2 ≤ n → n ≤ p → p ≤ B*n →
      moment normalization f p (n/2) (n/2) ≤ K * ceiling f γ₀ n := by
  have h := penalty_nonneg Colour
  refine ⟨exp (penalty Colour*(B*3)) * (3:ℝ)^γ₀,by positivity,?_⟩
  intro n p hn hp hB
  let j := n/2
  have hj : 0 < j := by unfold j; omega
  have h₁ : j ≤ n := Nat.div_le_self _ _
  have h₂ : (n:ℝ) ≤ 3*j := by exact_mod_cast (show n ≤ 3*j by unfold j; omega)
  have h₃ : (p:ℝ) ≤ B*(3*j) :=
    (show (p:ℝ) ≤ B*n by exact_mod_cast hB).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ : penalty Colour*p/j ≤ penalty Colour*(B*3) := by
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₃ h).trans_eq (by ring)
  have h₅ : 0 ≤ ceiling f γ₀ n :=
    (meanSpin_nonneg calibrated _ _).trans (mean_le_ceiling _ _ (hj.trans_le h₁))
  rw [moment_swap _ f hj (h₁.trans hp) le_rfl,mul_assoc]
  refine (moment_shorten calibrated f hj le_rfl (h₁.trans hp)).trans ?_
  refine mul_le_mul (exp_le_exp.mpr h₄) ?_ (meanSpin_nonneg calibrated f j) (exp_pos _).le
  refine ((mean_le_ceiling f γ₀ hj).trans (ceiling_compare f γ₀ hj h₁)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity)).mpr h₂) (by norm_num)) h₅

theorem stretch (hf : ∑ i, f i = 0) (B : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 2 ≤ n → n ≤ m → m ≤ B*n →
      ceiling f γ₀ n = meanSpin normalization f n →
      c * ceiling f γ₀ n ≤ meanSpin normalization f m := by
  obtain ⟨K,hK,h⟩ := upper_stretch (f := f) B
  obtain ⟨b,hb,g⟩ := lower_stretch (f := f) hK one_pos (B*2)
  obtain ⟨a,ha,r⟩ := lower_stretch (f := f) hK hb (B*2)
  refine ⟨a / (3*B+1:ℝ)^2,by positivity,?_⟩
  intro n m hn hm hB hn'
  let j := n/2
  have hj : 0 < j := by unfold j; omega
  have h₁ : j ≤ n := Nat.div_le_self _ _
  have h₂ : m-j ≤ (n-j)*(B*2) := by
    refine (Nat.sub_le _ _).trans (hB.trans ?_)
    rw [show (n-j)*(B*2)=B*(2*(n-j)) by ring]
    exact Nat.mul_le_mul_left _ (by unfold j; omega)
  have h₃ : (m:ℝ)/j ≤ 3*B+1 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show m ≤ (3*B+1)*j from hB.trans
      ((Nat.mul_le_mul_left B (show n ≤ 3*j by unfold j; omega)).trans (by nlinarith)))
  have h₄ := hj.trans_le h₁
  have hp : 0 ≤ ceiling f γ₀ n := by rw [hn']; exact meanSpin_nonneg calibrated _ _
  have h₅ := g n m j n h₄ h₁ hm h₂ _ hp (h n n hn le_rfl (hm.trans hB))
    (by rw [one_mul,hn']; exact moment_jensen calibrated _ hj h₁)
  rw [moment_swap _ _ hj h₁ (h₁.trans hm)] at h₅
  have h₆ := r n m j m (h₄.trans_le hm) h₁ hm h₂ _ hp (h n m hn hm hB) h₅
  let : NeZero m := ⟨(h₄.trans_le hm).ne'⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((3*B+1:ℝ)^2)]
  exact (h₆.trans (moment_restrict calibrated hf hj (h₁.trans hm))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ _) (meanSpin_nonneg calibrated _ _))

end Quench.Potts.Contact
end
