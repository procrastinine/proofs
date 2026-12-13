module

public import Quench.Three.Weak.BulkCut

/-!
# Choosing a thermodynamic window for each nonzero scaled field
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

open Spatial
variable {B U Z : ℕ → ℝ} {k W L : ℕ → ℕ} {T z : ℝ} {a : Colour → ℝ}

/-- Choose a logarithmic block count. Cutting the chain now costs
`o(|z|)`, while the quadratic error on the retained block is also
`o(|z|)`. -/
theorem logarithmic_blocks (hz : Tendsto Z atTop (𝓝 0)) (hne : ∀ᶠ i in atTop, Z i ≠ 0) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun i => (1/2:ℝ)^k i / |Z i|) atTop (𝓝 0) ∧
      Tendsto (fun i => (k i:ℝ)^2 * |Z i|) atTop (𝓝 0) := by
  have hex (i : ℕ) : ∃ k : ℕ, (0 < |Z i| ∧ |Z i| ≤ 1) →
      (3/4:ℝ)^(k+1) < |Z i| ∧ |Z i| ≤ (3/4)^k := by
    by_cases h : 0 < |Z i| ∧ |Z i| ≤ 1
    · obtain ⟨k,hk⟩ := exists_nat_pow_near_of_lt_one h.1 h.2
        (by norm_num : (0:ℝ) < 3/4) (by norm_num)
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose k hk using hex
  have hz' := hz.abs
  rw [abs_zero] at hz'
  have h : ∀ᶠ i in atTop, (3/4:ℝ)^(k i+1) < |Z i| ∧ |Z i| ≤ (3/4)^k i := by
    filter_upwards [hne,hz'.eventually_lt_const zero_lt_one] with i hi hi'
    exact hk i ⟨abs_pos.mpr hi,hi'.le⟩
  have ht : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [h,hz'.eventually_lt_const (by positivity : 0 < (3/4:ℝ)^m)] with i hi h₁
    by_contra! hh
    exact (hi.1.trans h₁).not_ge
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  refine ⟨k,ht,?_,?_⟩
  · have hu := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)/(3/4)) (by norm_num)).comp ht).div_const (3/4)
    rw [zero_div] at hu
    refine squeeze_zero' (.of_forall fun i => by positivity) ?_ hu
    filter_upwards [h] with i hi
    rw [Function.comp_apply,div_pow (1/2:ℝ) (3/4),div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [← pow_succ]; exact hi.1.le)
  · refine squeeze_zero' (.of_forall fun i => by positivity) ?_
      ((tendsto_pow_const_mul_const_pow_of_lt_one 2
        (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).comp ht)
    exact h.mono fun i hi => mul_le_mul_of_nonneg_left hi.2 (sq_nonneg _)

def cutLength (A β : ℝ) (k n : ℕ) := min n ⌈A * k * (velocity ell*β)⌉₊

theorem cut_long (hβ : Tendsto B atTop atTop) (hk : Tendsto k atTop atTop)
    (hl : Tendsto (fun i => (L i:ℝ)/(velocity ell * B i)) atTop atTop)
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun i => (cutLength A (B i) (k i) (L i):ℝ)/(velocity ell * B i))
      atTop atTop := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hβ.eventually (eventually_gt_atTop 0),hl.eventually (eventually_ge_atTop b),
    (ht.const_mul_atTop hA).eventually (eventually_ge_atTop b)] with i hi hi' h'
  have hv := mul_pos speed_pos hi
  rw [le_div_iff₀ hv,cutLength,Nat.cast_min,le_min_iff]
  exact ⟨(le_div_iff₀ hv).mp hi',(mul_le_mul_of_nonneg_right h' hv.le).trans (Nat.le_ceil _)⟩

theorem cut_short (hβ : Tendsto B atTop atTop) (hk : Tendsto k atTop atTop)
    {A : ℝ} (hA : 0 < A) :
    ∀ᶠ i in atTop, ∀ n : ℕ, (cutLength A (B i) (k i) n : ℝ) ≤
      k i * ((A+1)*(velocity ell*B i)) := by
  filter_upwards [(hβ.const_mul_atTop speed_pos).eventually (eventually_ge_atTop 1),
    hk.eventually (eventually_ge_atTop 1)] with i hi h'
  intro n
  let v := velocity ell * B i
  have hv : 1 ≤ v := hi
  have hv' := zero_lt_one.trans_le hv
  have hk' : (1:ℝ) ≤ k i := by exact_mod_cast h'
  have h₀ := Nat.ceil_lt_add_one (by positivity : 0 ≤ A * (k i:ℝ) * v)
  rw [cutLength,Nat.cast_min]
  exact (min_le_right _ _).trans (h₀.le.trans (show
    A * (k i:ℝ) * v + 1 ≤ k i * ((A+1)*v) by nlinarith))

end Quench.Potts.Three.Magnetic
end
