module

public import Quench.Response.Sparse
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Record lengths under a one-sided comparison of scales

A power upper bound for moving to a larger scale allows the record
comparison to hold on intervals of bounded aspect ratio. This also
allows one to select even usable lengths.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Sparse

open Real Filter Topology

variable {g : ℕ → ℝ} {a γ ζ K W B c : ℝ} {m n : ℕ}

def Growth (g : ℕ → ℝ) (ζ W : ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n → g n ≤ W * ((n:ℝ)/m)^ζ * g m

theorem scale_unbounded (hγ : a < γ) (hc : 0 < c)
    (hl : ∀ᶠ n : ℕ in atTop, c / (n:ℝ)^a ≤ g n) :
    ∀ B : ℝ, ∃ n, B < scale g γ n := by
  have hu := ((tendsto_rpow_atTop (sub_pos.mpr hγ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  intro B
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    ((hu.eventually (eventually_gt_atTop B)).and hl)).exists
  refine ⟨n, h₁.trans_le ?_⟩
  change c * (n:ℝ)^(γ-a) ≤ (n:ℝ)^γ * g n
  rw [Real.rpow_sub (by positivity), ← mul_div_assoc, mul_comm c,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem usable_iff (hm : 0 < m) :
    scale g γ m ≤ K * scale g γ n ↔
      g m ≤ K * ((n:ℝ)/m)^γ * g n := by
  rw [scale,scale,Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    ← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> convert h using 1 <;> ring

theorem Usable.compare (h : Usable g γ K n) (hm : 0 < m) (hle : m ≤ n) :
    g m ≤ K * ((n:ℝ)/m)^γ * g n := (usable_iff hm).mp (h m hle)

/-- A multiplicative error and the growth exponent control the change
of the weighted sequence on any interval of bounded aspect ratio. -/
theorem Growth.between (h : Growth g ζ W) (hw : 0 ≤ W)
    (hg : ∀ i, 0 ≤ g i) (hz : 0 ≤ ζ + γ)
    (hm : 0 < m) (hle : m ≤ n) (hb : (n:ℝ) ≤ B*m) :
    scale g γ n ≤ W * B^(ζ+γ) * scale g γ m := by
  have hn := hm.trans_le hle
  rw [scale,scale]
  calc
    _ ≤ (n:ℝ)^γ * (W * ((n:ℝ)/m)^ζ * g m) :=
      mul_le_mul_of_nonneg_left (h m n hm hle) (by positivity)
    _ = W * ((n:ℝ)/m)^(ζ+γ) * ((m:ℝ)^γ * g m) := by
      rw [Real.rpow_add (by positivity),Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) γ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity)).mpr hb) hz)
        hw) (mul_nonneg (by positivity) (hg m))

theorem Growth.extend (h : Growth g ζ W) (hw : 0 ≤ W)
    (hg : ∀ i, 0 ≤ g i) (hz : 0 ≤ ζ + γ)
    (hr : Usable g γ K n) (hn : 0 < n) (hm : 0 < m) (hb : (m:ℝ) ≤ B*n) :
    g m ≤ max K (W * B^(ζ+γ)) * ((n:ℝ)/m)^γ * g n := by
  apply (usable_iff hm).mp
  have hp : 0 ≤ scale g γ n := mul_nonneg (by positivity) (hg n)
  rcases le_total m n with hle|hle
  · exact (hr m hle).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  exact (h.between hw hg hz hn hle hb).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

theorem Growth.even (h : Growth g ζ W) (hw : 0 ≤ W)
    (hg : ∀ i, 0 ≤ g i) (hz : 0 ≤ ζ + γ)
    (hs : ∀ B : ℝ, ∃ n, B < scale g γ n) :
    ∃ᶠ n : ℕ in atTop, Even n ∧ Usable g γ (W * 2^(ζ+γ)) n := by
  rw [frequently_atTop]
  intro L
  obtain ⟨n,hn,hR⟩ := frequently_atTop.mp (records hs le_rfl) (L+2)
  let m := 2*(n/2)
  have hm : m ≤ n := by unfold m; omega
  refine ⟨m,by unfold m; omega,even_two_mul _,fun j hj => ?_⟩
  have hs' := hR j (hj.trans hm)
  rw [one_mul] at hs'
  exact hs'.trans (h.between hw hg hz (by unfold m; omega) hm
    (by exact_mod_cast (show n ≤ 2*m by unfold m; omega)))

end Quench.Sparse
