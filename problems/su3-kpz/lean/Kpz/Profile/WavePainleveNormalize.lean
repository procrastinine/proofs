module

public import Kpz.Profile.WavePainleveEnergy
public import Kpz.Profile.WavePainleveTruncate

/-!
# Recovering the absolute scale from the product

The trial functions need accurate differential equations and a small
second coordinate at the left endpoint. Their scale is fixed by testing
only the product at the right endpoint. There is no need to evaluate an
exponential normalization at any of the irrational limiting widths.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Kpz.Profile.Painleve

lemma abs_adjust {a b x : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ x) : |a-b| ≤ 2*x := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma norm_product {a b U V u v : ℝ}
    (h₁ : |a| ≤ 1) (h₂ : |b| ≤ 1)
    (hu : |u| ≤ 10^20) (hv : |V| ≤ 1)
    (he : |a*U-b*u| + |a*V-b*v| ≤ 1100*(1/10^46)) :
    |a^2*(U*V)-b^2*(u*v)| ≤ 1/10^22 := by
  have he₁ : |a*U-b*u| ≤ 1100*(1/10^46) := by linarith only [he,abs_nonneg (a*V-b*v)]
  have he₂ : |a*V-b*v| ≤ 1100*(1/10^46) := by linarith only [he,abs_nonneg (a*U-b*u)]
  have h₃ := abs_le.mp (prod_bound he₁ (prod_bound h₁ hv))
  have h₄ := abs_le.mp (prod_bound he₂ (prod_bound h₂ hu))
  exact abs_le.mpr ⟨by linarith only [h₃.1,h₄.1],by linarith only [h₃.2,h₄.2]⟩

private lemma recover {a b P T p t : ℝ} (h₁ : |a| ≤ 1) (h₂ : |b| ≤ 1) (hs : a+b = 1)
    (hr : |P-1| ≤ 1/10^20) (hr' : |T-1| ≤ 1/10^20)
    (hp : |a^2*P - b^2*T| ≤ 1/10^22) (ht : |a^2*p - b^2*t| ≤ 1/10^22)
    (hu : |p| ≤ 1) : |p-t| ≤ 1/10^18 := by
  have h₃ := abs_le.mp (prod_bound (prod_bound h₁ h₁) hr)
  have h₄ := abs_le.mp (prod_bound (prod_bound h₂ h₂) hr')
  have hv := abs_le.mp hp
  have hc : |a^2-b^2| ≤ 3/10^20 := by
    exact abs_le.mpr ⟨by linarith only [h₃.2,h₄.1,hv.1],by linarith only [h₃.1,h₄.2,hv.2]⟩
  have hd : 1/4 ≤ b := by
    have he := congrArg (fun x => x * (a-b)) hs
    linarith only [hs,(abs_le.mp hc).2,he]
  have hh : 1/16 ≤ b^2 := by nlinarith only [hd]
  have hz := abs_le.mp (prod_bound hc hu)
  have hw := abs_le.mp ht
  apply (mul_le_mul_iff_right₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/16) hh)).mp
  rw [← abs_of_nonneg (sq_nonneg b), ← abs_mul,abs_of_nonneg (sq_nonneg b)]
  exact abs_le.mpr ⟨by linarith only [hh,hz.2,hw.1],by linarith only [hh,hz.1,hw.2]⟩

/-- Conditions on a real trial pair. All tests except the equations
are bounds on values or a single endpoint normalization. -/
structure Trial (q : ℝ → ℝ) (y : ℝ) (u v du dv : ℝ → ℝ) : Prop where
  first : Smooth u du
  second : Smooth v dv
  left : v (-52) = 0
  right : 0 ≤ u 36
  normal : |u 36*v 36-1| ≤ 1/10^20
  bound : ∀ s ∈ window, |u s| ≤ 10^20
  eqU : ∀ s ∈ window, |du s-(y*u s/2 + q s*v s)| ≤ 1/10^46
  eqV : ∀ s ∈ window, |dv s-(q s*u s - y*v s/2)| ≤ 1/10^46

private lemma weights {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ l r : ℝ, |l| ≤ 1 ∧ |r| ≤ 1 ∧ l+r=1 ∧ l*a=r*b := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · exact ⟨0,1,by norm_num,by norm_num,by ring,by linarith⟩
  refine ⟨b/(a+b),a/(a+b),?_,?_,?_,?_⟩
  · rw [abs_of_nonneg (div_nonneg hb h.le)]
    exact (div_le_one h).mpr (by linarith)
  · rw [abs_of_nonneg (div_nonneg ha h.le)]
    exact (div_le_one h).mpr (by linarith)
  · rw [← add_div, add_comm b a, div_self h.ne']
  ring

namespace Trial

variable {q q' U V u v du dv : ℝ → ℝ} {f : ℝ → State} {y s : ℝ}
  (h : Trial q y u v du dv) (hp : Lax q y U V)
  (hq : HastingsMcLeod q q') (ha : Approximation f) (hy : y ∈ Icc (0:ℝ) 2.31)

include h hp hq ha hy

theorem stable (hs : s ∈ window) : |U s*V s-u s*v s| ≤ 1/10^18 := by
  obtain ⟨l,r,hl,hr,h₀,h₁⟩ := weights (hp.left 36) h.right
  have hu : Smooth U (fun z => y*U z/2 + q z*V z) := fun z _ => (hp.first z).hasDerivWithinAt
  have hv : Smooth V (fun z => q z*U z - y*V z/2) := fun z _ => (hp.second z).hasDerivWithinAt
  have he (x : ℝ) (hx : x ∈ window) : |l^2*(U x*V x) - r^2*(u x*v x)| ≤ 1/10^22 := by
    apply norm_product hl hr (h.bound x hx)
      (by rw [abs_of_nonneg (hp.right x)]; exact hp.small hq hy.1 x)
    apply energy ((hu.times l).sub (h.first.times r)) ((hv.times l).sub (h.second.times r))
      (q:=q) (fun z => (hq.positive z).le) hy.1 (by norm_num) (sub_eq_zero.mpr h₁) _ _ _ hx
    · rw [h.left,mul_zero,sub_zero]
      have hh := prod_bound hl (show |V (-52)| ≤ 1/10^50 by
        rw [abs_of_nonneg (hp.right _)]
        exact hp.left_second hq ha hy.1)
      exact hh.trans (by norm_num)
    · intro z hz
      have hh := abs_le.mp (prod_bound hr (h.eqU z hz))
      exact abs_le.mpr ⟨by linarith only [hh.2],by linarith only [hh.1]⟩
    intro z hz
    have hh := abs_le.mp (prod_bound hr (h.eqV z hz))
    exact abs_le.mpr ⟨by linarith only [hh.2],by linarith only [hh.1]⟩
  apply recover hl hr h₀ _ h.normal (he _ stop) (he _ hs)
  · rw [abs_of_nonneg (mul_nonneg (hp.left _) (hp.right _))]
    exact hp.unit hq _
  have hh := hp.right_product hq ha hy (le_refl 36)
  rw [tailExp,sub_self,mul_zero,neg_zero,exp_zero] at hh
  exact abs_le.mpr ⟨by linarith only [hh],by linarith only [hp.unit hq 36]⟩

end Trial

end Kpz.Profile.Painleve
