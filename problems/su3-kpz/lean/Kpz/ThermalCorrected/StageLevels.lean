import Kpz.ThermalCorrected.StageBase

/-!
# A fixed number of stages

The step of the recursion is repeated for all blocks of a list. All negligible errors grow only by constant factors, and the size of the small parts grows by a fixed
power of the lengths of the supports.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

section Arithmetic

/-- The numbers of one level: `θ` is the size of the negligible errors at this level, `D` is the target for the size of the small parts and `X` is the factor that has
accumulated. -/
structure LevelNumbers (χ B c y s D X θ : ℝ) (N : ℕ) : Prop where
  large : 30 ≤ χ
  bound : 1 ≤ B
  const : 2000*χ^8*B^2 ≤ c
  length : 1 ≤ y
  pair : (1+y)*(1+Real.sqrt N) ≤ s
  factor : 1 ≤ X
  pos : 0 < θ
  target : s*(c^2*θ) ≤ D
  small : c*(2*c*y^2*X*D) ≤ 1

namespace LevelNumbers
variable {χ B c y s D X θ : ℝ} {N : ℕ} (H : LevelNumbers χ B c y s D X θ N)
include H

theorem basic : 1 ≤ c ∧ 1 ≤ χ ∧ 0 ≤ D ∧ 1 ≤ s ∧ 1 ≤ χ^3 ∧ χ^3 ≤ χ^8 ∧ χ^4 ≤ χ^8 ∧ χ^7 ≤ χ^8 ∧ B ≤ B^2 ∧ D ≤ X*D ∧ y ≤ y^2 ∧ 0 ≤ X*D := by
  have h₁ : 1 ≤ χ := by linarith [H.large]
  have h₂ : 1 ≤ χ^8 := one_le_pow₀ h₁
  have hB := H.bound
  have h₃ : 1 ≤ B^2 := one_le_pow₀ hB
  have hc : 1 ≤ c := le_trans (by nlinarith) H.const
  have hs : 1 ≤ s := by
    have := H.length
    have h₀ := Real.sqrt_nonneg (N:ℝ)
    exact le_trans (by nlinarith) H.pair
  have hθ := H.pos
  have hD : 0 ≤ D := le_trans (by positivity) H.target
  have hy := H.length
  exact ⟨hc,h₁,hD,hs,one_le_pow₀ h₁,pow_le_pow_right₀ h₁ (by omega),pow_le_pow_right₀ h₁ (by omega),pow_le_pow_right₀ h₁ (by omega),by nlinarith,
    le_mul_of_one_le_left hD H.factor,by nlinarith,mul_nonneg (by linarith [H.factor]) hD⟩

theorem powers : 2000*(χ^3*B) ≤ c ∧ 2000*(χ^4*B) ≤ c ∧ 2000*(χ^7*B^2) ≤ c ∧ 2000*χ^3 ≤ c ∧ 2000*χ^4 ≤ c ∧ 2000*χ^7 ≤ c := by
  obtain ⟨hc,hχ,hD,hs,h₃,h₃',h₄,h₇,hB₂,hXD,hy₂,hXD₀⟩ := H.basic
  have hB := H.bound
  have hk := H.const
  have hB₁ : 1 ≤ B^2 := one_le_pow₀ hB
  have hp : 0 ≤ χ^8 := by positivity
  have key {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ χ^8) (hb : 0 ≤ b) (hb' : b ≤ B^2) : 2000*(a*b) ≤ c := by
    refine le_trans ?_ hk
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha' hb' hb hp) (by norm_num)
  have hχ₀ : 0 ≤ χ := by linarith
  refine ⟨key (by positivity) h₃' (by linarith) hB₂,key (by positivity) h₄ (by linarith) hB₂,key (by positivity) h₇ (by positivity) le_rfl,?_,?_,?_⟩
  · simpa using key (by positivity) h₃' zero_le_one hB₁
  · simpa using key (by positivity) h₄ zero_le_one hB₁
  · simpa using key (by positivity) h₇ zero_le_one hB₁

/-- The target is small. -/
theorem target_small : c*(y^2*(X*D)) ≤ 1 ∧ c*(X*D) ≤ 1 ∧ c*D ≤ 1 ∧ c*(c*(y^2*(X*D))) ≤ 1 := by
  obtain ⟨hc,hχ,hD,hs,h₃,h₃',h₄,h₇,hB₂,hXD,hy₂,hXD₀⟩ := H.basic
  have hy := H.length
  have hy₁ : 1 ≤ y^2 := one_le_pow₀ hy
  have hz : 0 ≤ y^2*(X*D) := by positivity
  have k₀ : c*(c*(y^2*(X*D))) ≤ 1 := by
    have : c*(2*c*y^2*X*D) = 2*(c*(c*(y^2*(X*D)))) := by ring
    have h₁ := H.small
    have h₂ : 0 ≤ c*(c*(y^2*(X*D))) := by positivity
    linarith
  have k₁ : c*(y^2*(X*D)) ≤ 1 := le_trans (le_mul_of_one_le_left (by positivity) hc) k₀
  have k₂ : c*(X*D) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hXD₀ hy₁) (by linarith)) k₁
  exact ⟨k₁,k₂,(mul_le_mul_of_nonneg_left hXD (by linarith)).trans k₂,k₀⟩

/-- The numbers for the terms of the average. -/
theorem first {ω F v x : ℝ} (hω : 0 ≤ ω) (hω' : ω ≤ X*D) (hF : 0 ≤ F) (hF' : F ≤ D) (hv : 0 ≤ v) (hv' : v ≤ 2*θ^8) (hx : 1 ≤ x) (hx' : x ≤ y) :
    StageNumbers χ B (c*θ) ω F v s x (Real.sqrt N) := by
  obtain ⟨hc,hχ,hD,hs,h₃,h₃',h₄,h₇,hB₂,hXD,hy₂,hXD₀⟩ := H.basic
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆⟩ := H.powers
  obtain ⟨k₁,k₂,k₃,k₄⟩ := H.target_small
  have hθ := H.pos
  have hB := H.bound
  have hsε : s*(c*θ) ≤ D := le_trans (by
    have : c*θ ≤ c^2*θ := mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
    exact mul_le_mul_of_nonneg_left this (by linarith)) H.target
  have hD₁ : D ≤ 1 := le_trans (le_mul_of_one_le_left hD hc) k₃
  have hp : c ≤ c^8 := le_self_pow₀ hc (by norm_num)
  refine ⟨H.large,hB,by positivity,(le_mul_of_one_le_left (by positivity) hs).trans (hsε.trans hD₁),hω,hF,hv,hx,Real.sqrt_nonneg _,le_trans ?_ H.pair,?_,?_,?_⟩
  · have := Real.sqrt_nonneg (N:ℝ)
    gcongr
  · calc 24*χ^3*(B*v) ≤ 24*χ^3*(B*(2*θ^8)) := by gcongr
      _ = 48*(χ^3*B)*θ^8 := by ring
      _ ≤ c^8*θ^8 := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hp) (by positivity)
        have : 0 ≤ χ^3*B := by positivity
        linarith
      _ = _ := by ring
  · have h₀ : 24*χ^3*(ω+F) ≤ c*(X*D) := by
      calc _ ≤ 24*χ^3*(X*D+X*D) := by gcongr; linarith
        _ = 48*χ^3*(X*D) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hXD₀
    linarith
  · calc 24*χ^3*(s*(c*θ)) ≤ 24*χ^3*D := by gcongr
      _ ≤ c*D := mul_le_mul_of_nonneg_right (by linarith) hD
      _ ≤ 1 := k₃

/-- The numbers for the average. -/
theorem second {ω F v x x' : ℝ} (hω : 0 ≤ ω) (hω' : ω ≤ X*D) (hF : 0 ≤ F) (hF' : F ≤ D) (hv : 0 ≤ v) (hv' : v ≤ 24*χ^3*(B*(c*θ)^8)+23*B*θ^8) (hx : 1 ≤ x) (hx' : x ≤ y)
    (hxx : 1 ≤ x') (hxx' : x' ≤ y) :
    StageNumbers χ (χ*B) (c^2*θ) (24*χ^3*(x*(ω+F)+s*(B*(c*θ)))) F v s x' (Real.sqrt N) := by
  obtain ⟨hc,hχ,hD,hs,h₃,h₃',h₄,h₇,hB₂,hXD,hy₂,hXD₀⟩ := H.basic
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆⟩ := H.powers
  obtain ⟨k₁,k₂,k₃,k₄⟩ := H.target_small
  have hθ := H.pos
  have hB := H.bound
  have hy := H.length
  have hX := H.factor
  have hsε := H.target
  have hD₁ : D ≤ 1 := le_trans (le_mul_of_one_le_left hD hc) k₃
  have hsB : B*(s*(c*θ)) ≤ D := by
    have h₁ : B ≤ c := le_trans (by nlinarith [mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ B)]) p₁
    calc _ ≤ c*(s*(c*θ)) := by gcongr
      _ = s*(c^2*θ) := by ring
      _ ≤ D := hsε
  have hp : c ≤ c^8 := le_self_pow₀ hc (by norm_num)
  have hz : 0 ≤ y^2*(X*D) := by positivity
  have hyz : X*D ≤ y^2*(X*D) := le_mul_of_one_le_left hXD₀ (one_le_pow₀ hy)
  have hω₁ : 24*χ^3*(x*(ω+F)+s*(B*(c*θ))) ≤ 72*χ^3*(y^2*(X*D)) := by
    have e₁ : x*(ω+F) ≤ 2*(y^2*(X*D)) := by
      calc _ ≤ y^2*(X*D+X*D) := mul_le_mul (hx'.trans hy₂) (by linarith) (by linarith) (by positivity)
        _ = _ := by ring
    have e₂ : s*(B*(c*θ)) ≤ y^2*(X*D) := by
      calc _ = B*(s*(c*θ)) := by ring
        _ ≤ _ := by linarith
    calc _ ≤ 24*χ^3*(2*(y^2*(X*D))+y^2*(X*D)) := by gcongr
      _ = _ := by ring
  refine ⟨H.large,by nlinarith,by positivity,(le_mul_of_one_le_left (by positivity) hs).trans (hsε.trans hD₁),?_,hF,hv,hxx,Real.sqrt_nonneg _,le_trans ?_ H.pair,?_,?_,?_⟩
  · have : 0 ≤ x := by linarith
    positivity
  · have := Real.sqrt_nonneg (N:ℝ)
    gcongr
  · have hc₈ : 1 ≤ c^8 := one_le_pow₀ hc
    have e₁ : v ≤ 47*χ^3*B*(c^8*θ^8) := by
      calc v ≤ 24*χ^3*(B*(c^8*θ^8))+23*B*θ^8 := by rw [← mul_pow]; exact hv'
        _ ≤ 24*χ^3*(B*(c^8*θ^8))+23*(χ^3*B)*(c^8*θ^8) := by
          have h₁ : B ≤ χ^3*B := le_mul_of_one_le_left (by linarith) h₃
          have h₂ : θ^8 ≤ c^8*θ^8 := le_mul_of_one_le_left (by positivity) hc₈
          gcongr
        _ = _ := by ring
    calc 24*χ^3*(χ*B*v) ≤ 24*χ^3*(χ*B*(47*χ^3*B*(c^8*θ^8))) := by gcongr
      _ = 1128*(χ^7*B^2)*(c^8*θ^8) := by ring
      _ ≤ c^8*(c^8*θ^8) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hp) (by positivity)
        have : 0 ≤ χ^7*B^2 := by positivity
        linarith
      _ = _ := by ring
  · have e₁ : 24*χ^3*(72*χ^3*(y^2*(X*D))+D) ≤ 1 := by
      have e₂ : 72*χ^3*(y^2*(X*D)) ≤ c*(y^2*(X*D)) := mul_le_mul_of_nonneg_right (by linarith) hz
      have e₃ : D ≤ c*(y^2*(X*D)) := by
        calc D ≤ y^2*(X*D) := hXD.trans hyz
          _ ≤ _ := le_mul_of_one_le_left hz hc
      calc _ ≤ 24*χ^3*(c*(y^2*(X*D))+c*(y^2*(X*D))) := by gcongr
        _ = 48*χ^3*(c*(y^2*(X*D))) := by ring
        _ ≤ c*(c*(y^2*(X*D))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 1 := k₄
    calc _ ≤ 24*χ^3*(72*χ^3*(y^2*(X*D))+D) := by gcongr
      _ ≤ 1 := e₁
      _ ≤ χ*B := by nlinarith
  · calc 24*χ^3*(s*(c^2*θ)) ≤ 24*χ^3*D := by gcongr
      _ ≤ c*D := mul_le_mul_of_nonneg_right (by linarith) hD
      _ ≤ 1 := k₃

/-- The small parts and the errors after one stage. -/
theorem next {ω F G₁ G₂ : ℝ} (hω : 0 ≤ ω) (hω' : ω ≤ X*D) (hF : 0 ≤ F) (hF' : F ≤ D) (hx' : Real.sqrt G₁ ≤ y) (hxx' : Real.sqrt G₂ ≤ y) :
    stageWave χ B (c*θ) s (c^2*θ) G₁ G₂ ω F N ≤ 2*c*y^2*X*D ∧ χ*(χ*B*(c^2*θ)^8) ≤ (c^3*θ)^8 := by
  obtain ⟨hc,hχ,hD,hs,h₃,h₃',h₄,h₇,hB₂,hXD,hy₂,hXD₀⟩ := H.basic
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆⟩ := H.powers
  have hθ := H.pos
  have hB := H.bound
  have hy := H.length
  have hX := H.factor
  have hsε := H.target
  have hp : c ≤ c^8 := le_self_pow₀ hc (by norm_num)
  have hsB : s*(B*(c*θ)) ≤ D := by
    have h₁ : B ≤ c := le_trans (by nlinarith [mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ B)]) p₁
    calc _ = B*(s*(c*θ)) := by ring
      _ ≤ c*(s*(c*θ)) := by gcongr
      _ = s*(c^2*θ) := by ring
      _ ≤ D := hsε
  have hsN := Real.sqrt_nonneg (N:ℝ)
  constructor
  · have hy₀ : 0 ≤ y := by linarith
    have hz : 0 ≤ y*(X*D) := by positivity
    have hyz : X*D ≤ y*(X*D) := le_mul_of_one_le_left hXD₀ hy
    have e₁ : 24*χ^3*(Real.sqrt G₁*(ω+F)+s*(B*(c*θ)))+F ≤ 73*χ^3*(y*(X*D)) := by
      have f₁ : Real.sqrt G₁*(ω+F) ≤ 2*(y*(X*D)) := by
        calc _ ≤ y*(X*D+X*D) := mul_le_mul hx' (by linarith) (by linarith) hy₀
          _ = _ := by ring
      have f₂ : F ≤ χ^3*(y*(X*D)) := (by linarith : F ≤ y*(X*D)).trans (le_mul_of_one_le_left hz h₃)
      calc _ ≤ 24*χ^3*(2*(y*(X*D))+y*(X*D))+χ^3*(y*(X*D)) :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add f₁ (hsB.trans (hXD.trans hyz))) (by positivity)) f₂
        _ = _ := by ring
    have e₂ : (Real.sqrt G₂+Real.sqrt N)*(χ*B*(c^2*θ)) ≤ χ*B*(y^2*(X*D)) := by
      have f₁ : Real.sqrt G₂+Real.sqrt N ≤ s := le_trans (by nlinarith) H.pair
      calc _ ≤ s*(χ*B*(c^2*θ)) := by gcongr
        _ = χ*B*(s*(c^2*θ)) := by ring
        _ ≤ χ*B*(y^2*(X*D)) := by
          refine mul_le_mul_of_nonneg_left (hsε.trans (hXD.trans (le_mul_of_one_le_left hXD₀ (one_le_pow₀ hy)))) (by positivity)
    have e₃ : Real.sqrt G₂*(24*χ^3*(Real.sqrt G₁*(ω+F)+s*(B*(c*θ)))+F) ≤ 73*χ^3*(y^2*(X*D)) := by
      calc _ ≤ y*(73*χ^3*(y*(X*D))) := mul_le_mul hxx' e₁ (by positivity) hy₀
        _ = _ := by ring
    have hz₂ : 0 ≤ y^2*(X*D) := by positivity
    have e₄ : 73*χ^4+χ^2*B ≤ 2*c := by
      have h₁ : χ^2 ≤ χ^4 := pow_le_pow_right₀ hχ (by omega)
      have h₂ : χ^2*B ≤ χ^4*B := mul_le_mul_of_nonneg_right h₁ (by linarith)
      have h₃ : 0 ≤ χ^4*B := by positivity
      linarith
    calc stageWave χ B (c*θ) s (c^2*θ) G₁ G₂ ω F N ≤ χ*(73*χ^3*(y^2*(X*D))+χ*B*(y^2*(X*D))) :=
          mul_le_mul_of_nonneg_left (add_le_add e₃ e₂) (by linarith)
      _ = (73*χ^4+χ^2*B)*(y^2*(X*D)) := by ring
      _ ≤ 2*c*(y^2*(X*D)) := mul_le_mul_of_nonneg_right e₄ hz₂
      _ = _ := by ring
  · calc _ = χ^2*B*(c^2*θ)^8 := by ring
      _ ≤ c^8*(c^2*θ)^8 := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hp) (by positivity)
        have h₁ : χ^2 ≤ χ^4 := pow_le_pow_right₀ hχ (by omega)
        have h₂ : χ^2*B ≤ χ^4*B := mul_le_mul_of_nonneg_right h₁ (by linarith)
        have : 0 ≤ χ^4*B := by positivity
        linarith
      _ = _ := by ring

end LevelNumbers
/-- A bound for the inputs of the wave estimate at all levels. -/
def levelSize (Λ A₀ : ℝ) (ρ w M : ℕ) (ν : ℝ) : ℝ := Λ^(2*ρ+3*w*M+2)*((M+2)*(A₀^(ρ+3*w*M+1)*(30000*5^M*ν)))

/-- The size of the operators that do not follow the rows at a level. -/
def restSize (A₀ : ℝ) (ρ w M : ℕ) (ν : ℝ) (i : ℕ) : ℝ := i*(A₀^(ρ+3*w*M+1)*(6000*5^M*ν))

theorem level_sizes {Λ A₀ ν ϖ μ : ℝ} (hΛ : 1 ≤ Λ) (hA : 1 ≤ A₀) (hϖ : 0 ≤ ϖ) (hμ : 0 ≤ μ) (hν : ϖ*μ ≤ ν) {ρ w M i : ℕ} (hi : i+1 ≤ M) :
    0 ≤ ν ∧ 4*(5124*5^i*ν)+5124*ϖ*μ ≤ 5124*5^(i+1)*ν ∧
      restSize A₀ ρ w M ν i+A₀^(ρ+3*w*i+w+1)*(5124*5^i*ν+2*ϖ*μ) ≤ restSize A₀ ρ w M ν (i+1) ∧ 0 ≤ restSize A₀ ρ w M ν i ∧
      stageSize Λ A₀ ρ (3*w*i) w (restSize A₀ ρ w M ν i) (5124*5^i*ν) ϖ μ ≤ levelSize Λ A₀ ρ w M ν := by
  have hν₀ : 0 ≤ ν := (mul_nonneg hϖ hμ).trans hν
  have h5 : (1:ℝ) ≤ 5^i := one_le_pow₀ (by norm_num)
  have h5M : (5:ℝ)^i*5 ≤ 5^M := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hi
  have hAp : 1 ≤ A₀^(ρ+3*w*M+1) := one_le_pow₀ hA
  have h₅ : 5^i*ν*5 ≤ 5^M*ν := by nlinarith
  have h₆ : ν ≤ 5^i*ν := le_mul_of_one_le_left hν₀ h5
  have e₁ : 4*(5124*5^i*ν)+5124*ϖ*μ ≤ 5124*5^(i+1)*ν := by rw [pow_succ]; linarith
  have hwi : ρ+3*w*i+w+1 ≤ ρ+3*w*M+1 := by nlinarith
  have hA' : A₀^(ρ+3*w*i+w+1) ≤ A₀^(ρ+3*w*M+1) := pow_le_pow_right₀ hA hwi
  have e₂ : A₀^(ρ+3*w*i+w+1)*(5124*5^i*ν+2*ϖ*μ) ≤ A₀^(ρ+3*w*M+1)*(6000*5^M*ν) := by
    refine mul_le_mul hA' (by linarith) ?_ (by linarith)
    have : 0 ≤ ϖ*μ := mul_nonneg hϖ hμ
    nlinarith
  have e₃ : 0 ≤ A₀^(ρ+3*w*M+1)*(6000*5^M*ν) := by positivity
  have e₄ : 0 ≤ restSize A₀ ρ w M ν i := mul_nonneg (Nat.cast_nonneg _) e₃
  have e₅ : restSize A₀ ρ w M ν i+A₀^(ρ+3*w*i+w+1)*(5124*5^i*ν+2*ϖ*μ) ≤ restSize A₀ ρ w M ν (i+1) := by
    simp only [restSize]
    push_cast
    linarith
  refine ⟨hν₀,e₁,e₅,e₄,?_⟩
  have e₆ : restSize A₀ ρ w M ν (i+1) ≤ M*(A₀^(ρ+3*w*M+1)*(6000*5^M*ν)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) e₃
  have e₇ : (4*(5124*5^i*ν)+5124*ϖ*μ)+ϖ*(4*μ) ≤ A₀^(ρ+3*w*M+1)*(6000*5^M*ν) := by
    have h₁ : (4*(5124*5^i*ν)+5124*ϖ*μ)+ϖ*(4*μ) ≤ 6000*5^M*ν := by linarith
    exact h₁.trans (le_mul_of_one_le_left (by positivity) hAp)
  unfold stageSize levelSize
  have hMr : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have hϖμ : 0 ≤ ϖ*μ := mul_nonneg hϖ hμ
  refine mul_le_mul (pow_le_pow_right₀ hΛ (by nlinarith)) ?_ ?_ (by positivity)
  · calc _ ≤ M*(A₀^(ρ+3*w*M+1)*(6000*5^M*ν))+A₀^(ρ+3*w*M+1)*(6000*5^M*ν) := by linarith
      _ ≤ _ := by nlinarith
  · positivity

end Arithmetic

section Exact
variable {d : ℕ} [NeZero d] (η ξ : Bond d) (S : Cartesian (One d)) (β : ℝ)

/-- The exact average of the current at a cut over the choices of the registers. -/
def exactAverage {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {γ : ℝ} (P : RegisterRows R d e γ) (V : Network HalfSpin.rows) (O₀ : Mat (Cfg 2 1))
    (n r c : ℕ) : List (List ι) → Joint Ω d (n+1)
  | [] => carried (R.amplitude V O₀ []) (cutFlow η ξ S β Ω n c r)
  | T :: L => ∑ j : Fin T.length, (((T.length:ℝ)⁻¹:ℝ):ℂ)•turnBy (auxHom Ω (Cfg d (n+1)) (R.sort V L.flatten (T.drop (T.length-j)))ᴴ)
                (turnBy (P.list (n+1) (T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1))ᴴ (exactAverage P V O₀ n r c L))

end Exact

section State
variable {d : ℕ} [NeZero d] {η ξ : Bond d} {S : Cartesian (One d)} {β : ℝ} {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {γ : ℝ}
  {P : RegisterRows R d e γ} {n : ℕ} {τ : ι → ℝ} {μ₀ : ℝ} {E : RegisterEnds P η n τ μ₀}

theorem Stage.mono {z : ℝ} {h r ρ k s N : ℕ} {L : List ι} {hL : L.Nodup} {g g' g₀ g₀' : ℕ} {N₀ N₀' μ μ' a a' u u' P₀ P₀' B B' κ κ' ω ω' : ℝ} {O : Fin 2 → Fin 2 → Mat Ω}
    {Y : Fin N → Joint Ω d (n+1)} (H : Stage ξ S β E z h r ρ k s L hL g g₀ N₀ μ a u P₀ B κ ω O Y) (hg : g ≤ g') (hg₀ : g₀ ≤ g₀') (hN : N₀ ≤ N₀') (hμ : μ ≤ μ') (ha : a ≤ a') (hu : u ≤ u')
    (hP : P₀ ≤ P₀') (hB : B ≤ B') (hκ : κ ≤ κ') (hω : ω ≤ ω') : Stage ξ S β E z h r ρ k s L hL g' g₀' N₀' μ' a' u' P₀' B' κ' ω' O Y :=
  ⟨fun x => let ⟨Z,hZ⟩ := H.form x; ⟨Z,hZ.mono hg hN hμ ha hu hP⟩,H.free,fun b => let ⟨Q,hQ⟩ := H.small b; ⟨Q,hQ.mono hg₀ hB hκ hω⟩⟩

theorem Lengths.mono {h m k l w s N r ρ g g' j D D' : ℕ} (H : Lengths h e m k l w n s N r ρ g j D) (hg : g' ≤ g) (hD : D' ≤ D) : Lengths h e m k l w n s N r ρ g' j D' :=
  ⟨H.radius,H.first,H.second,by have := H.start; omega,H.ends,H.enter,(Nat.mul_le_mul_right e hD).trans H.list,by have := H.finish; omega⟩

theorem flipLength_mono {k l w ρ g g' j : ℕ} (h : g ≤ g') : flipLength k l w ρ g j ≤ flipLength k l w ρ g' j := by unfold flipLength; omega

/-- An average of unitary conjugations does not increase the norm. -/
theorem average_turn_bound {T : List ι} (hT : T ≠ []) {A : List ι} (V : Network HalfSpin.rows) (hTA : ∀ i ∈ T, i ∉ A) {X Y : Joint Ω d (n+1)} {b : ℝ} (h : ‖X-Y‖ ≤ b) :
    ‖∑ j : Fin T.length, (((T.length:ℝ)⁻¹:ℝ):ℂ)•turnBy (auxHom Ω (Cfg d (n+1)) (R.sort V A (T.drop (T.length-j)))ᴴ)
          (turnBy (P.list (n+1) (T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1))ᴴ X)-
        ∑ j : Fin T.length, (((T.length:ℝ)⁻¹:ℝ):ℂ)•turnBy (auxHom Ω (Cfg d (n+1)) (R.sort V A (T.drop (T.length-j)))ᴴ)
          (turnBy (P.list (n+1) (T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1))ᴴ Y)‖ ≤ b := by
  have hTr : (0:ℝ) < T.length := by exact_mod_cast List.length_pos_iff.mpr hT
  rw [← sum_sub_distrib]
  have h₁ (j : Fin T.length) : ‖(((T.length:ℝ)⁻¹:ℝ):ℂ)•turnBy (auxHom Ω (Cfg d (n+1)) (R.sort V A (T.drop (T.length-j)))ᴴ)
          (turnBy (P.list (n+1) (T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1))ᴴ X)-
        (((T.length:ℝ)⁻¹:ℝ):ℂ)•turnBy (auxHom Ω (Cfg d (n+1)) (R.sort V A (T.drop (T.length-j)))ᴴ)
          (turnBy (P.list (n+1) (T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1))ᴴ Y)‖ ≤ (T.length:ℝ)⁻¹*b := by
    have hs := R.sort_unit V (A:=A) (B:=T.drop (T.length-j)) fun i hi => hTA i (List.mem_of_mem_drop hi)
    rw [← smul_sub,← turnBy_sub,← turnBy_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),turnBy_norm_eq,turnBy_norm_eq]
    · gcongr
    · rw [conjTranspose_conjTranspose]
      exact (RegisterEnds.list_unit (P:=P) (n:=n) _ 0 (n+1)).1
    · rw [conjTranspose_auxHom,conjTranspose_conjTranspose,← map_mul,mul_eq_one_comm.mp hs,map_one]
  refine (norm_sum_le_of_le _ fun j _ => h₁ j).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end State

end Kpz.ThermalCorrected
