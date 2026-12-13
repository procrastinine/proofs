module

public import Squeezing.GraphEnergyClippedScales
public import Squeezing.GraphEnergyTorusCubes

@[expose] public section

/-!
# A spatial criterion for a bounded inverse trace

Averaging phase differences over a box of side m must cost at most
a constant times m to the power s, relative to the original bonds.
The resulting inverse trace is extensive whenever s is below the
dimension of the boxes.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)


variable {d L : ℕ} {C s : ℝ}

structure Boxes (p : Walk Γ) (d L : ℕ) (C s : ℝ) : Prop where
  side : 0 < L
  cost : 0 < C
  power : 0 ≤ s
  boxes : ∀ m : ℕ, 0 < m → m ≤ L → ∃ S : Finset Γ,
    m^d ≤ S.card ∧ (m = L → S = univ) ∧ ∀ k : Mode Γ,
      ∑ x ∈ S, step x k ≤ (S.card:ℝ)*(C*(m:ℝ)^s)*p.rate k

theorem scales (h : p.Boxes d L C s) : p.Scales (2*C) (2^s) (2^d) := by
  have hc := h.cost
  have hh (n : ℕ) : ∃ S : Finset Γ, (S=univ ∨ ((2:ℝ)^d)^n ≤ S.card) ∧
      p.Detects S (2*C*(2^s)^n) ∧ (L ≤ 2^n → S=univ) := by
    let m := min (2^n) L
    have hm : 0 < m := lt_min (by positivity) h.side
    obtain ⟨S,hs,hf,hw⟩ := h.boxes m hm (min_le_right _ _)
    have ht : L ≤ 2^n → S = univ := fun a => hf (min_eq_right a)
    refine ⟨S,?_,?_,ht⟩
    · rcases le_total L (2^n) with hx|hx
      · exact Or.inl (ht hx)
      right
      rw [show m = 2^n from min_eq_left hx] at hs
      rw [←pow_mul,mul_comm, pow_mul]
      exact_mod_cast hs
    intro k hk
    apply window_large (lt_of_lt_of_le (by positivity : 0 < m^d) hs)
    refine (hw k).trans ?_
    have ha : (m:ℝ)^s ≤ ((2:ℝ)^s)^n := by
      rw [←Real.rpow_mul_natCast (by norm_num),mul_comm,Real.rpow_natCast_mul (by norm_num)]
      have hv : (m:ℝ) ≤ 2^n := by exact_mod_cast (min_le_left (2^n) L)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hv h.power
    have hr := p.rate_nonneg k
    have hu := mul_le_mul_of_nonneg_right ha (show 0 ≤ (S.card:ℝ)*C*p.rate k by positivity)
    linarith only [hu,mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg (α:=ℝ) S.card)]
  refine ⟨by positivity,by positivity,by positivity,fun n => ?_,?_⟩
  · obtain ⟨S,ha,hb,_⟩ := hh n
    exact ⟨S,ha,hb⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt L (by norm_num : 1 < (2:ℕ))
  obtain ⟨S,_,ha,hb⟩ := hh n
  exact ⟨n,hb hn.le ▸ ha⟩

def boxCost (d : ℕ) (C s : ℝ) := traceCost (2*C) (2^s) (2^d)

theorem boxes_trace (h : p.Boxes d L C s) (hs : s < d) (hμ : 0 ≤ μ) :
    p.trace μ ≤ boxCost d C s * volume Γ := by
  refine p.trace_uniform (p.scales h) hμ ?_
  rw [←Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs

end Walk


end Squeezing.GraphEnergy.Clipped
