module

public import Mbl.Heisenberg.Thermal.Scales
public import Mbl.Heisenberg.Interval

/-!
# A thermal trial observable from two insulating intervals

Subtracting two corrected cumulative charges cancels all spins outside
the two cuts. Only two errors remain in its commutator. For the overlap
with the spin at the origin, the corrections are supported far away.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Mbl.Memory Mbl.Counting Matrix Finset Filter
open scoped Matrix.Norms.L2Operator Topology

variable {W β b g C ζ : ℝ} {ω : ℤ → ℝ} {l₀ : ℕ} {c : ℝ → ℝ}
    {Λ : Finset ℤ} {x y : ℤ} {l : ℕ}

/-- Connected correlation of a local observable with the spin at zero. -/
def response (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) : Op Λ →ₗ[ℂ] ℂ where
  toFun A := gibbs (H Λ W ω) β (A * centered (H Λ W ω) β (Z Λ 0))
  map_add' A B := by simp only [gibbs, add_mul, mul_add, trace_add, add_div]
  map_smul' z A := by
    simp only [gibbs, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul,
      RingHom.id_apply, mul_div_assoc]

/-- A lower bound for the overlap with a block number. The bound is
required only after the two endpoint corrections have receded from zero. -/
def CutOverlap (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) : Prop :=
  ∃ f : ℝ, 0 < f ∧ ∀ᶠ l : ℕ in atTop, ∀ x y : ℤ, x+l < -(l:ℤ) → (l:ℤ) ≤ y →
    ∀ᶠ n : ℕ in atTop, ∀ D E : Op (box n),
      Supported (Finset.Ioc x (x+l)) D → ‖D‖ ≤ l →
      Supported (Finset.Ioc y (y+l)) E → ‖E‖ ≤ l →
      f ≤ ‖response (box n) W ω β ((left (box n) y + E) - (left (box n) x + D))‖

theorem paired_trial {f R d : ℝ}
    (hx : Insulating Λ W ω x l d) (hy : Insulating Λ W ω y l d)
    (hxy : x ≤ y) (hr : (y:ℝ) - x + 2*l ≤ R)
    (ho : ∀ D E : Op Λ, Supported (Finset.Ioc x (x+l)) D → ‖D‖ ≤ l →
      Supported (Finset.Ioc y (y+l)) E → ‖E‖ ≤ l →
      f ≤ ‖response Λ W ω β ((left Λ y + E) - (left Λ x + D))‖) :
    Trial (H Λ W ω) β (Z Λ 0) f R (2*d) := by
  obtain ⟨D,hD,hDs,hDn,hDc⟩ := hx
  obtain ⟨E,hE,hEs,hEn,hEc⟩ := hy
  let A := (left Λ y + E) - (left Λ x + D)
  have hA : IsSelfAdjoint A :=
    ((left_selfAdjoint Λ y).add hE).sub ((left_selfAdjoint Λ x).add hD)
  refine ⟨A,?_,?_,?_⟩
  · have he : A = (left Λ y - left Λ x) + (E-D) := by unfold A; abel
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add (left_sub_norm hxy Λ) (norm_sub_le _ _)).trans
      (by linarith))
  · have he (G : Op Λ) : G*A-A*G =
        (G*(left Λ y + E) - (left Λ y + E)*G) -
          (G*(left Λ x + D) - (left Λ x + D)*G) := by
      unfold A
      rw [mul_sub, sub_mul]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add hEc hDc).trans_eq (two_mul _).symm)
  · rw [hA.star_eq]
    exact ho D E hDs hDn hEs hEn

theorem memory_of_pair
    (h : ∀ t, Tendsto (fun n => finite (box n) W ω β t) atTop (𝓝 (c t)))
    (hb : 0 < b) (hg : 0 < g) (hz : 2*b/g < ζ)
    (hp : ThermalPair W ω b g C l₀) (ho : CutOverlap W ω β) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T → B * T^(-ζ) ≤ triangular c T := by
  obtain ⟨K,hK,htr⟩ := hp
  obtain ⟨f,hf,ho⟩ := ho
  obtain ⟨L,hL⟩ := eventually_atTop.1 ho
  have hK' := zero_lt_one.trans_le hK
  refine memory_of_trials (C := 2*C) (l₀ := max l₀ L) h hb hg hz hf
    (show 0 < 3*K by positivity) ?_
  intro l hl
  obtain ⟨x,y,hx,hy,hdx,hdy,he⟩ := htr l (le_trans (le_max_left _ _) hl)
  filter_upwards [he,hL l ((le_max_right _ _).trans hl) x y hx hy] with n hn hov
  rw [mul_assoc (2:ℝ)]
  refine paired_trial hn.1 hn.2 (by omega) ?_ hov
  have hyl : 0 ≤ (y:ℝ) := by exact_mod_cast (by omega : 0 ≤ y)
  linarith

end Mbl.Heisenberg.Thermal
