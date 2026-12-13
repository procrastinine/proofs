module

public import Monitored.Rounding

/-!
# A single power test and a square crossing at fixed critical probabilities
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

open Filter Topology

variable {n : ℕ} {p r q s D : ℝ}

def momentCap (k : ℕ) (D : ℝ) := exp (2*((k:ℝ)+1)^2 * D^2)

theorem shift_estimate (hn : 0 < n) (hp : Shift p q (D/n)) (hr : Shift r s (D/n))
    (k : ℕ) {a : ℝ} (ha : 0 < a) (f : Config ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    plane n q s n f ≤ a * plane n p r n f + (a^k)⁻¹ * momentCap k D := by
  have h := compare_plane hp hr n n k ha f hf
  have he : 2*n*n*((k:ℝ)+1)^2*(D/n)^2 = 2*((k:ℝ)+1)^2 * D^2 := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  rw [he] at h
  exact h

/-- Choose a single base large enough to absorb the moment loss, leaving
a strictly summable exponent. -/
theorem choose_base {μ : ℝ} (hμ : 1 < μ) (C D : ℝ) :
    ∃ (a : Scales) (u : ℝ) (k : ℕ), 0 < u ∧
      u * (C / (a.B:ℝ)^μ) + (u^k)⁻¹ * momentCap k D ≤ 1 / a.β := by
  let ν := (1+μ)/2
  let v := (μ-1)/4
  have hν : 1 < ν := by dsimp [ν]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have h1 : 0 < μ - (ν + v) := by dsimp [ν,v]; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (ν/v)
  have h2 : 0 < v*k - ν := sub_pos.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hv).mp hk)
  have hz : Tendsto (fun x : ℝ => C * x^(-(μ-(ν+v))) +
      x^(-(v*k-ν)) * momentCap k D) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop h1).const_mul C).add
      ((tendsto_rpow_neg_atTop h2).mul_const (momentCap k D))
  obtain ⟨B,hB,h⟩ := ((eventually_ge_atTop (4:ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually (hz.eventually_lt_const zero_lt_one))).exists
  have hB' : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  refine ⟨⟨B,hB,ν,hν⟩,(B:ℝ)^v,k,by positivity,?_⟩
  change _ ≤ 1 / (B:ℝ)^ν
  rw [le_div_iff₀ (by positivity)]
  rw [neg_sub,neg_sub,rpow_sub hB',rpow_add hB',rpow_sub hB',rpow_mul_natCast hB'.le] at h
  apply le_trans _ h.le
  exact le_of_eq (by ring)

theorem plane_sub (n t : ℕ) (p r : ℝ) (f g : Config ℕ → ℝ) :
    plane n p r t (fun x => f x - g x) = plane n p r t f - plane n p r t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [plane,ih,independent_sub]

theorem lower_shift (hn : 0 < n) (h : Close p r q s (D/n)) {c : ℝ} (hc : 0 < c)
    (f : Config ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hl : c ≤ plane n p r n f) :
    c^2 / (4 * momentCap 1 D) ≤ plane n q s n f := by
  have hd : 0 < momentCap 1 D := exp_pos _
  let a := 2 * momentCap 1 D / c
  have ha : 0 < a := by unfold a; positivity
  have hb := hl.trans (shift_estimate hn h.gates_rev h.wires_rev 1 ha f hf)
  have he : (a^1)⁻¹ * momentCap 1 D = c/2 := by
    dsimp only [a]
    field_simp
  rw [he] at hb
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [show a * (c^2/(4*momentCap 1 D)) = c/2 by dsimp only [a]; field_simp; norm_num]
  linarith

theorem nondegenerate (hn : 0 < n) (h : Close p r q s (D/n)) {c : ℝ} (hc : 0 < c)
    (f : Config ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hl : c ≤ plane n p r n f) (hu : plane n p r n f ≤ 1-c) :
    c^2 / (4 * momentCap 1 D) ≤ plane n q s n f ∧
    plane n q s n f ≤ 1 - c^2 / (4 * momentCap 1 D) := by
  refine ⟨lower_shift hn h hc f hf hl,?_⟩
  have h1 : c ≤ plane n p r n (fun x => 1 - f x) := by
    rw [plane_sub, plane_const h.gates.pos.le h.gates.lt.le h.wires.pos.le h.wires.lt.le]
    linarith
  have h2 := lower_shift hn h hc (fun x => 1 - f x)
    (fun x => ⟨sub_nonneg.mpr (hf x).2,sub_le_self _ (hf x).1⟩) h1
  rw [plane_sub, plane_const h.gates.nonneg h.gates.le_one h.wires.nonneg h.wires.le_one] at h2
  linarith

/-- Both inputs use only independent bits at the fixed probabilities
`p` and `r`. In the second test an outside filling may depend on the annulus. -/
structure Critical (p r : ℝ) : Prop where
  crossing_estimate : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c ≤ plane n p r n (crossing n) ∧ plane n p r n (crossing n) ≤ 1-c
  annuli : ∃ μ C : ℝ, 1 < μ ∧ ∀ a : Scales, ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
    ∀ i : ℕ × (ℕ × ℕ), i.1 < Nat.log a.B n → i.2.1 < 2*n → i.2.2 < n →
      plane n p r n (annulus (circle n hn) a (range n) (2*n) (crossing n) i) ≤ C/(a.B:ℝ)^μ

theorem Critical.inputs (h : Critical p r) (k m : ℕ → ℕ)
    (hs : ∀ᶠ n : ℕ in atTop, Close p r (1 - (1 - 1/(n:ℝ))^(k n)) (m n / (n:ℝ)) (D/n)) :
    ∃ (a : Scales) (b : ℝ), 0 < b ∧
      (∀ᶠ n in atTop, ∃ hn : 0 < n, armTest n (k n) (m n) n a hn) ∧
      ∀ᶠ n in atTop, b ≤ bernoulliSurvival n (k n) (m n) n ∧
        bernoulliSurvival n (k n) (m n) n ≤ 1-b := by
  obtain ⟨c,hc,hbox⟩ := h.crossing_estimate
  obtain ⟨μ,C,hμ,harm⟩ := h.annuli
  obtain ⟨a,u,j,hu,hu'⟩ := choose_base hμ C D
  have hd : 0 < momentCap 1 D := exp_pos _
  refine ⟨a,c^2 / (4 * momentCap 1 D),by positivity,?_,?_⟩
  · filter_upwards [hs,harm a,eventually_gt_atTop 0] with n hh he hn
    refine ⟨hn,?_⟩
    intro i hi hj hk
    rw [matched]
    have hv := shift_estimate hn hh.gates hh.wires j hu
      (annulus (circle n hn) a (range n) (2*n) (crossing n) i)
      (fun _ => ⟨flag_nonneg _,flag_le _⟩)
    exact hv.trans ((add_le_add (mul_le_mul_of_nonneg_left (he hn i hi hj hk) hu.le) le_rfl).trans hu')
  · filter_upwards [hs,hbox,eventually_gt_atTop 0] with n hh he hn
    rw [bernoulliSurvival,matched]
    exact nondegenerate hn hh hc _ (fun _ => ⟨flag_nonneg _,flag_le _⟩) he.1 he.2

end Cylinder

end Monitored.Row
