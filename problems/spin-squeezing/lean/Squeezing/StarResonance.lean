module

public import Squeezing.StarFirst

@[expose] public section

/-!
# Sharp profile, gain and timing tolerance at the first return
-/

noncomputable section
namespace Squeezing.Star
open Filter
open scoped Topology

open ChainOperators Exchange SpinBath Mixed MixedNoise PairNoise
open scoped InnerProductSpace
open ExchangeStar
open Complex (I)
variable {N : ℕ → ℕ} {σ : ∀ k, Op (N k)} {w u ε : ℕ → ℝ}
variable {a ρ g μ h U : ℝ}

def G (a ρ g μ h : ℝ) :=
  1+6*(10*angleError a ρ g μ - sensitivity a ρ g μ*h)^2+
    120*angleError a ρ g μ^2 + (g*Real.sqrt ρ*h+leaked ρ g μ)^2 + 2*leaked ρ g μ^2

def best (a ρ g μ : ℝ) :=
  (60*sensitivity a ρ g μ*angleError a ρ g μ - g*Real.sqrt ρ*leaked ρ g μ) /
    (6*sensitivity a ρ g μ^2 + ρ*g^2)

theorem G_positive (a ρ g μ h : ℝ) : 0 < G a ρ g μ h := by
  unfold G; positivity

theorem advantage (a μ h : ℝ) (hρ : 0 < ρ) (hg : 0 < g) :
    G a ρ g μ h = G a ρ g μ (best a ρ g μ) +
      (6*sensitivity a ρ g μ^2 + ρ*g^2)*(h-best a ρ g μ)^2 := by
  have he : (6*sensitivity a ρ g μ^2 + ρ*g^2)*best a ρ g μ =
      60*sensitivity a ρ g μ*angleError a ρ g μ - g*Real.sqrt ρ*leaked ρ g μ := by
    unfold best
    rw [mul_div_cancel₀ _ (by positivity)]
  unfold G
  linear_combination 2*(h-best a ρ g μ)*he +
    g^2*(h^2-best a ρ g μ^2)*(Real.sq_sqrt hρ.le)

theorem best_earlier (ht : Tune a ρ g) (ha : 0 < a) (hρ : 0 < ρ) (hg : 0 < g)
    (hm : 0 < μ) : best a ρ g μ < 0 := by
  have hc := tuned_positive ht hρ hg
  have hw := omega_pos
  have hf : angleError a ρ g μ < 0 := by
    unfold angleError
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (sub_neg.mpr (lt_trans (b:=(0:ℝ)) (by
        rw [neg_mul,neg_mul,neg_div]; exact neg_neg_of_pos (by positivity))
        (by positivity))) (by positivity)) (by norm_num)
  have hA : 0 < sensitivity a ρ g μ := by unfold sensitivity; positivity
  have hM : 0 < leaked ρ g μ := by unfold leaked; positivity
  unfold best
  exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_trans
    (mul_neg_of_pos_of_neg (by positivity) hf) (by positivity))) (by positivity)

/-- On a scale w=√m, with μ=lim w^5/N, the optimized squared Wineland
parameter times m² tends to the positive coefficient below. -/
theorem first_return (hs : Scale w N μ) (ht : Tune a ρ g)
    (hρ : 0 < ρ) (hg : 0 < g) (hσ : Detector σ a ρ g w u ε)
    (hu : Tendsto (fun k => w k*(u k-1)) atTop (𝓝 h)) :
    Vanishing σ ∧ Tendsto (fun k => w k^4 * cost (σ k)) atTop
      (𝓝 (4*G a ρ g μ h/(c a ρ g 1)^2)) := by
  have hc := tuned_positive ht hρ hg
  have h₁ := near_return hs.grows hu
  have hw : Tendsto (fun k => w k^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hs.grows
  have h₂ := Path.sharp hσ hw (by positivity)
    (linear_limit hs.grows h₁ a ρ g) (third_limit hs ht hu)
    (fifth_limit hs ht h₁) (leading_limit hs.grows hu ρ g) (correction_limit hs h₁ a ρ g)
  refine ⟨h₂.1,?_⟩
  have hh := h₂.2
  simp only [←pow_mul,show 2*2=4 by rfl] at hh
  convert hh using 2
  simp only [G,profile,Complex.ofReal_re,Complex.ofReal_im]
  ring

end Squeezing.Star
