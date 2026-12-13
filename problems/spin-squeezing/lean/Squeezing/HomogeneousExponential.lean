module

public import Squeezing.HomogeneousPole

@[expose] public section

/-!
# A single exponential tail on an arbitrary charge-conserving magnet
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open GraphEnergy GraphDynamics GraphEnergy.Torus

namespace Images

variable {N d L : ℕ} [NeZero L] {J Jz x : ℝ} {K : Op N}

def numerator (e : Fin N ≃ Point d L) (x : ℝ) : Mat N :=
  Matrix.of fun i j => if i = j then 0 else
    ∏ a : Fin d, (x^((e i-e j) a).val + x^(L-((e i-e j) a).val))/2

def denominator (d L : ℕ) (x : ℝ) := x*((1-x^L)/2)^d

/-- Summing the exponential over images in each coordinate produces two
geometric series. There is no same-site interaction. -/
def kernel (e : Fin N ≃ Point d L) (x : ℝ) : Mat N :=
  (denominator d L x)⁻¹ • numerator e x

omit [NeZero L] in
theorem entry (e : Fin N ≃ Point d L) (x : ℝ) {i j : Fin N} (h : i ≠ j) :
    kernel e x i j =
      x⁻¹ * ∏ a : Fin d, (x^((e i-e j) a).val + x^(L-((e i-e j) a).val))/(1-x^L) := by
  rw [kernel,Matrix.smul_apply,smul_eq_mul,numerator,Matrix.of_apply,ite_eq_right h,
    denominator,Finset.prod_div_distrib,Finset.prod_div_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,mul_inv_rev,
    inv_pow,inv_inv,div_eq_mul_inv]
  have h2 : (2:ℝ)^d ≠ 0 := by positivity
  rw [show ∀ a b : ℝ, (2^d*a*x⁻¹)*(b*(2^d)⁻¹) = x⁻¹*(b*a) by
    intro a b
    field_simp]

omit [NeZero L] in
theorem numerator_analytic (e : Fin N ≃ Point d L) (i j : Fin N) :
    AnalyticOnNhd ℝ (fun t => numerator e t i j) Set.univ := by
  intro t _
  simp only [numerator,Matrix.of_apply]
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact analyticAt_const
  simp only [ite_eq_right h]
  apply Finset.analyticAt_fun_prod
  intro a _
  rw [show (fun u : ℝ => (u^((e i-e j) a).val + u^(L-((e i-e j) a).val))/2) =
    fun u => (u^((e i-e j) a).val + u^(L-((e i-e j) a).val))*(2:ℝ)⁻¹ by
      funext u; rw [div_eq_mul_inv]]
  exact ((analyticAt_id.pow _).add (analyticAt_id.pow _)).mul analyticAt_const

theorem denominator_analytic (d L : ℕ) :
    AnalyticOnNhd ℝ (denominator d L) Set.univ := by
  intro t _
  unfold denominator
  simp only [div_eq_mul_inv]
  exact analyticAt_id.mul (((analyticAt_const.sub (analyticAt_id.pow L)).mul analyticAt_const).pow d)

theorem denominator_pos (d L : ℕ) [NeZero L] (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 < denominator d L x := by
  have hp : 0 < 1-x^L := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (NeZero.ne _))
  exact mul_pos hx.1 (pow_pos (by positivity) d)

omit [NeZero L] in
theorem at_one (e : Fin N ≃ Point d L) :
    numerator e 1 = allPairs N - 1 := by
  ext i j
  by_cases h : i = j <;> simp [numerator,allPairs,h]

def perturb (e : Fin N ≃ Point d L) (K : Op N) (J Jz x : ℝ) :=
  K + bonds (J • kernel e x) (Jz • kernel e x)

theorem twists (e : Fin N ≃ Point d L) (hd : 0 < d)
    (hk : SpinHamiltonian K) (hs : Separates J Jz) :
    ∀ᶠ x in cocountable, x ∈ Set.Ioo (0:ℝ) 1 → Twists (perturb e K J Jz x) := by
  have hz : denominator d L 1 = 0 := by simp [denominator,zero_pow hd.ne']
  filter_upwards [generic_pole isPreconnected_univ (Set.mem_univ 1)
    (denominator_analytic d L) (numerator_analytic e) hz (at_one e) hk hs] with a ha
  intro h
  exact affine_twists (hk.plus (bonds_physical _ _))
    (recover K J Jz (numerator e a) (denominator_pos d L h).ne') (ha (Set.mem_univ _))

theorem all_sizes (hd : 0 < d) {K : ∀ k, Op (extra d k+2)}
    (hk : ∀ k, SpinHamiltonian (K k)) (hs : Separates J Jz) :
    ∀ᶠ x in cocountable, x ∈ Set.Ioo (0:ℝ) 1 →
       LateGain (fun k => perturb (label hd k) (K k) J Jz x) := by
  have h : ∀ᶠ x in cocountable, ∀ k, x ∈ Set.Ioo (0:ℝ) 1 →
      Twists (perturb (label hd k) (K k) J Jz x) :=
    generic_forall fun k => twists _ hd (hk k) hs
  filter_upwards [h] with x hx
  exact fun h' => optimum (extra_top hd) fun k => hx k h'

theorem axial (hd : 0 < d) {K : ∀ k, Op (extra d k+2)}
    (hk : ∀ k, SpinHamiltonian (K k)) (hz : Jz ≠ 0) :
    ∀ᶠ x in cocountable, x ∈ Set.Ioo (0:ℝ) 1 →
       LateGain (fun k => perturb (label hd k) (K k) 0 Jz x) :=
  all_sizes hd hk (Or.inl ⟨rfl,hz⟩)

end Images

end Squeezing.Homogeneous
