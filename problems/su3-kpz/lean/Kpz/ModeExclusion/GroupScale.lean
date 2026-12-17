import Kpz.ModeExclusion.UnitTransition

/-!
# A moving observation frame with arbitrary drift

A unit block rescales to width δ. Choosing ⌈1/δ⌉ consecutive blocks
makes the width of a group lie between one and two. Rounding the
drift in units of this group width leaves a bounded displacement
for every fixed offset, independently of the speed of the frame.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

def frame (p : ℕ) (s : ℝ) : ℤ := ⌊s / p⌋

def point (p : ℕ) (δ s : ℝ) (j : ℤ) :=
  ((p:ℝ)*j + (frame p s:ℝ)*p - s)*δ

def movingPair (k : Kernel) (L s : ℝ) (j : ℤ) :=
  blockAverage k ⌈L⌉₊ L⁻¹ (point ⌈L⌉₊ L⁻¹ s j)

lemma point_error {p : ℕ} (hp : 0 < p) {δ : ℝ} (hd : 0 < δ) (s : ℝ) (j : ℤ) :
    |point p δ s j - p*δ*j| ≤ p*δ := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have h₁ := (le_div_iff₀ hp').mp (Int.floor_le (s / p))
  have h₂ := (div_lt_iff₀ hp').mp (Int.lt_floor_add_one (s / p))
  have hl : |(frame p s:ℝ)*p - s| ≤ p := by
    unfold frame
    rw [abs_le]
    constructor <;> linarith
  rw [show point p δ s j - p*δ*j = ((frame p s:ℝ)*p-s)*δ by unfold point; ring,
    abs_mul,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_right hl hd.le

lemma mesh_width {L : ℝ} (hL : 1 ≤ L) : 1 ≤ (⌈L⌉₊:ℝ)*L⁻¹ ∧ (⌈L⌉₊:ℝ)*L⁻¹ ≤ 2 := by
  have hp : 0 < L := by linarith
  rw [← div_eq_mul_inv,le_div_iff₀ hp,div_le_iff₀ hp,one_mul]
  exact ⟨Nat.le_ceil L,by linarith [Nat.ceil_lt_add_one hp.le]⟩

theorem UnitLaw.moving {k : Kernel} (h : UnitLaw k) {L : ℕ → ℝ}
    (hp : ∀ t, 0 < L t) (hg : Tendsto L atTop atTop) (s : ℕ → ℝ) :
    GroupLaw (fun t => ⌈L t⌉₊) (fun t => movingPair k (L t) (s t)) := by
  have he (t j) := point_error (Nat.ceil_pos.mpr (hp t)) (inv_pos.mpr (hp t)) (s t) j
  refine ⟨tendsto_nat_ceil_atTop.comp hg,fun j => ?_,?_⟩
  · apply h.compact.groups (δ:=fun t => (L t)⁻¹)
      (x:=fun t => point ⌈L t⌉₊ (L t)⁻¹ (s t) j) (fun t => inv_pos.mpr (hp t))
      (R:=2*|(j:ℝ)|+4) (by positivity)
    filter_upwards [hg.eventually (eventually_ge_atTop 1)] with t ht
    have h₁ := (mesh_width ht).2
    have h₂ := he t j
    have h₃ : |point ⌈L t⌉₊ (L t)⁻¹ (s t) j| ≤
        (⌈L t⌉₊:ℝ)*(L t)⁻¹ + 2*|(j:ℝ)| := by
      let x := point ⌈L t⌉₊ (L t)⁻¹ (s t) j
      let r := (⌈L t⌉₊:ℝ)*(L t)⁻¹
      have hr : 0 ≤ r := zero_le_one.trans (mesh_width ht).1
      have hh := abs_add_le (x-r*j) (r*j)
      rw [sub_add_cancel,abs_mul r,abs_of_nonneg hr] at hh
      exact hh.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)))
    linarith
  · obtain ⟨v,C,hc,hv⟩ := h.sheet
    refine ⟨v,C,hc,?_⟩
    filter_upwards [hg.eventually (eventually_ge_atTop 1)] with t ht j hj
    let x := point ⌈L t⌉₊ (L t)⁻¹ (s t) j
    let r := (⌈L t⌉₊:ℝ)*(L t)⁻¹
    obtain ⟨hr,hr'⟩ := mesh_width ht
    have hs : |x-r*j| ≤ r := he t j
    have hh : r*|(j:ℝ)| ≤ |x|+r := by
      have h' := abs_sub x (x-r*j)
      rw [sub_sub_cancel,abs_mul,abs_of_nonneg (show 0 ≤ r from zero_le_one.trans hr)] at h'
      exact h'.trans (add_le_add le_rfl hs)
    have hd : 2*r ≤ |x| := by
      have hr' : 1 ≤ r := hr
      nlinarith
    obtain ⟨U,V,mU,mV,P,Q,a,b,⟨D⟩⟩ := hv x r hr hr' hd
    exact D.remote (inv_pos.mpr (hp t)) hr hs

/-- A covariance between single blocks determines all the grouped
pairings by spatial translation. -/
theorem matches_of_scaled {k : Kernel} {L s : ℝ}
    (h : ∀ x y : ℝ, ⟪A x,B y⟫ = k L⁻¹ ((x-y-s)*L⁻¹)) :
    Matches A B ⌈L⌉₊ (movingPair k L s) := by
  let p := ⌈L⌉₊
  intro i
  let φ := fun j : ℕ => (j:ℤ)-i-frame p s
  refine ⟨φ,fun j l he => ?_,fun j => ?_⟩
  · unfold φ at he
    omega
  · rw [grouped,grouped,real_inner_smul_left,real_inner_smul_right,
      ← mul_assoc,← sq,inv_pow,Real.sq_sqrt (by positivity),← div_eq_inv_mul,sum_inner]
    unfold movingPair blockAverage
    refine congrArg (· / (p:ℝ)) ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun a _ => ?_
    rw [inner_sum,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun b _ => ?_
    rw [h]
    congr 1
    unfold point φ p
    push_cast
    ring

theorem UnitLaw.pulse_small {k : Kernel} (h : UnitLaw k)
    {L : ℕ → ℝ} (hp : ∀ t, 0 < L t) (hg : Tendsto L atTop atTop)
    (s : ℕ → ℝ) {V W : ℕ → ℝ → H}
    (ha : ∀ n, WhiteBlock (V n) 1 M) (hb : ∀ n, WhiteBlock (W n) 1 M)
    (he : ∀ᶠ t in atTop, ∀ x y : ℝ,
      ⟪V t x,W t y⟫ = k (L t)⁻¹ ((x-y-s t)*(L t)⁻¹)) :
    UpperZero (fun t N => |⟪pulse (V t) N,pulse (W t) N⟫|) :=
  (h.moving hp hg s).small ha hb (he.mono fun _ ht => matches_of_scaled ht)

end Kpz.ModeExclusion
