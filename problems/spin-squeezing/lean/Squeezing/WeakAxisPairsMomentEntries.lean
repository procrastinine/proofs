module

public import Squeezing.WeakAxisPairsDiameter

@[expose] public section

/-!
# Localization in the spin deficit

A positive shift of the Hamiltonian controls an off-diagonal matrix
element by its two diagonal energies. In the localization error this
matrix element is multiplied by the square of the difference between
the weights at its endpoints.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


namespace Moment
open GraphDynamics
open GraphSpin (P P_hermitian P_commute Band)
variable {H K : Op N} {C : ℝ}

def cost (H : Op N) (a : ℝ) (v : Space N) := expval H v + a*‖v‖^2

theorem pair_sum (hb : Band 2 H) (v w : Space N) :
    (∑ p ∈ pairs N, GraphDynamics.entry H v w p.1 p.2) = (⟪v,H w⟫_ℂ).re := by
  rw [sum_pairs,sum_entry]
  intro l k hl
  have he : P N l (H (P N k w)) = 0 := DFunLike.congr_fun (hb hl) w
  simp only [GraphDynamics.entry,P_hermitian,he,inner_zero_right,Complex.zero_re]

theorem disjoint {l k : ℕ} (hne : l ≠ k) (v : Space N) :
    ⟪P N l v,P N k v⟫_ℂ = 0 := by
  rw [P_hermitian,P_diff hne,inner_zero_right]

theorem polarize (hs : H.toLinearMap.IsSymmetric)
    (hp : ∀ x : Space N, 0 ≤ cost H a x) {x y : Space N} (ho : ⟪x,y⟫_ℂ = 0) :
    2*|(⟪x,H y⟫_ℂ).re| ≤ cost H a x + cost H a y := by
  have h₁ := hp (x+y)
  have h₂ := hp (x-y)
  unfold cost at h₁ h₂ ⊢
  rw [norm_add_sq (𝕜:=ℂ),ho] at h₁
  rw [norm_sub_sq (𝕜:=ℂ),ho] at h₂
  simp only [RCLike.re_to_complex,Complex.zero_re,mul_zero,add_zero,sub_zero] at h₁ h₂
  have h₃ := form_polarize hs x y
  have h₄ := form_plus_minus H x y
  rcases le_total 0 (⟪x,H y⟫_ℂ).re with hx|hx
  · rw [abs_of_nonneg hx]
    linarith only [h₂,h₃,h₄]
  · rw [abs_of_nonpos hx]
    linarith only [h₁,h₃,h₄]

theorem entry_bound (hs : H.toLinearMap.IsSymmetric)
    (hp : ∀ x : Space N, 0 ≤ cost H a x) (v : Space N) (l k : ℕ)
    (f c : ℕ → ℝ) (h₁ : (f l-f k)^2 ≤ 4*c l) (h₂ : (f l-f k)^2 ≤ 4*c k) :
    |(f l-f k)^2*GraphDynamics.entry H v v l k| ≤
      2*(c l*cost H a (P N l v)+c k*cost H a (P N k v)) := by
  by_cases hn : l = k
  · subst k
    have hc : 0 ≤ c l := by linarith only [h₁,sq_nonneg (f l-f l)]
    rw [sub_self,sq,zero_mul,zero_mul,abs_zero]
    have := hp (P N l v)
    positivity
  have he := polarize hs hp (disjoint hn v)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),GraphDynamics.entry]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (f l-f k)),
    mul_le_mul_of_nonneg_right h₁ (hp (P N l v)),
    mul_le_mul_of_nonneg_right h₂ (hp (P N k v))]

theorem sum_endpoints (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ p ∈ pairs N, 2*(f p.1 + f p.2)) ≤ 20*∑ i ∈ range (N+1), f i := by
  have hl := pair_left (N:=N) (fun i => Real.sqrt (f i))
  have hr := pair_right (N:=N) (fun i => Real.sqrt (f i))
  simp only [Real.sq_sqrt (hf _)] at hl hr
  rw [←mul_sum,sum_add_distrib]
  linarith only [hl,hr]

theorem localization (hs : H.toLinearMap.IsSymmetric) (hb : Band 2 H)
    (hp : ∀ x : Space N, 0 ≤ cost H a x)
    (f c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hf : ∀ l k : ℕ, l ≤ k+2 → k ≤ l+2 → (f l-f k)^2 ≤ 4*c l)
    (v : Space N) :
    |(⟪weight N f v,weight N f (H v)⟫_ℂ).re-expval H (weight N f v)| ≤
      10*∑ i ∈ range (N+1), c i*cost H a (P N i v) := by
  let u := weight N f (weight N f v)
  have he : (⟪v,H u⟫_ℂ).re = (⟪u,H v⟫_ℂ).re := by
    rw [←hs.apply_clm]
    exact inner_re_symm (𝕜:=ℂ) (H v) _
  have hx : ⟪weight N f v,weight N f (H v)⟫_ℂ = ⟪u,H v⟫_ℂ :=
    ((weight_symm N f).apply_clm _ _).symm
  have hh (p : ℕ × ℕ) (hp' : p ∈ pairs N) :
      |GraphDynamics.entry H u v p.1 p.2 + GraphDynamics.entry H v u p.1 p.2 -
        2*GraphDynamics.entry H (weight N f v) (weight N f v) p.1 p.2| ≤
      2*(c p.1*cost H a (P N p.1 v)+c p.2*cost H a (P N p.2 v)) := by
    obtain ⟨_,hl,hk⟩ := mem_filter.mp hp'
    have hu := hf _ _ hk hl
    rw [←neg_sub,neg_sq] at hu
    refine le_trans (le_of_eq ?_) (entry_bound hs hp v _ _ f c (hf _ _ hl hk) hu)
    simp only [u,GraphDynamics.entry,P_weight,map_smul,re_smul_left,re_smul]
    congr 1
    ring
  have ht := ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)).trans
    (sum_endpoints (fun i => c i*cost H a (P N i v)) (fun i => mul_nonneg (hc i) (hp _)))
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,pair_sum hb,pair_sum hb,pair_sum hb,he] at ht
  rw [hx,expval,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2]

end Moment

end Pairs
end Squeezing.WeakAxis
