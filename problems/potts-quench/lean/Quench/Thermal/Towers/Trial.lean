module

public import Quench.Thermal.Towers.Rigidity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Building tests in the open spacelike square

Center the two angular variables at π. A single unweighted cosine
integral on the centered interval gives a shifted sinc. Finite linear
combinations and limits with uniform decay on the two frequency
families will suffice for the Fourier identities.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

def Family (o : Offsets) (a : ℝ) := a = o.α ∨ a = o.β

def Frequency (o : Offsets) (i : ℕ) (z : ℝ) :=
  ∃ a, o.Family a ∧ (z = i+a ∨ z = -(i+a))

def Decay (o : Offsets) (v : ℝ) (K : ℝ → ℝ) (C : ℝ) :=
  ∀ i z, o.Frequency i z → |K z| ≤ C * J i ^ (-v)

def Valid (o : Offsets) (v : ℝ) (K : ℝ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ o.Decay v K C

def raw (a z : ℝ) := sinc (π*(a+z))

inductive Generated (o : Offsets) (v : ℝ) : (ℝ → ℝ) → Prop
  | basic (a : ℝ) : Generated o v (raw a)
  | add {K U : ℝ → ℝ} : Generated o v K → Generated o v U →
      Generated o v (fun z => K z + U z)
  | scale {K : ℝ → ℝ} (c : ℝ) : Generated o v K → Generated o v (fun z => c * K z)
  | limit {F : ℕ → ℝ → ℝ} {K : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
      (hf : ∀ n, Generated o v (F n)) (hb : ∀ n, o.Decay v (F n) C)
      (hl : ∀ i z, o.Frequency i z → Tendsto (fun n => F n z) atTop (𝓝 (K z))) :
      Generated o v K

variable {o : Offsets} {v C a z : ℝ} {i : ℕ} {K U : ℝ → ℝ}

theorem Family.pos (h : o.Family a) : 0 < a := by
  rcases h with rfl|rfl
  · exact o.positive
  exact o.β_pos

theorem Family.lt (h : o.Family a) : a < 1 := by
  rcases h with rfl|rfl
  · linarith [o.gap,o.upper]
  linarith [o.positive,o.upper]

theorem Family.plus (h : o.Family a) (i : ℕ) : o.Frequency i (i+a) :=
  ⟨a,h,Or.inl rfl⟩

theorem Family.minus (h : o.Family a) (i : ℕ) : o.Frequency i (-(i+a)) :=
  ⟨a,h,Or.inr rfl⟩

theorem Frequency.abs_le (h : o.Frequency i z) : (i:ℝ) ≤ |z| := by
  obtain ⟨a,ha,hz⟩ := h
  have he : (i:ℝ) ≤ |(i:ℝ)+a| :=
    (le_add_of_nonneg_right ha.pos.le).trans (le_abs_self _)
  rcases hz with rfl|rfl
  · exact he
  rw [abs_neg]
  exact he

theorem decay_of_first (o : Offsets) (hv : v ≤ 1) (a : ℝ) (hK : ∀ z, |K z| ≤ 1)
    (hd : ∀ z, |a+z| * |K z| ≤ 1) : o.Decay v K (2+|a|) := by
  intro i z hz
  have hh : (i:ℝ) ≤ |a+z| + |a| := hz.abs_le.trans
    (by simpa using abs_add_le (a+z) (-a))
  have hu : J i * |K z| ≤ 2+|a| := by
    unfold J
    linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (K z)),hd z,hK z,
      mul_le_mul_of_nonneg_left (hK z) (abs_nonneg a)]
  rw [rpow_neg (J_pos i).le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos (J_pos _) _),mul_comm]
  refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg (K z))).trans hu
  exact (rpow_le_rpow_of_exponent_le (one_le_J i) hv).trans_eq (rpow_one _)

theorem raw_valid (o : Offsets) (hv : v ≤ 1) (a : ℝ) : o.Valid v (raw a) := by
  refine ⟨2+|a|,by positivity,o.decay_of_first hv a (fun z => abs_sinc_le_one _) fun z => ?_⟩
  by_cases hz : a+z = 0
  · simp [hz]
  have hh := pi_pos
  rw [raw,sinc_of_ne_zero (mul_ne_zero hh.ne' hz),abs_div,abs_mul,abs_of_pos hh]
  have he := abs_pos.mpr hz
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm π |a+z|]
  exact mul_le_mul_of_nonneg_left ((abs_sin_le_one _).trans (by linarith [two_le_pi] : (1:ℝ) ≤ π)) he.le

theorem Valid.scale (h : o.Valid v K) (a : ℝ) : o.Valid v (fun z => a * K z) := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨|a| * C,mul_nonneg (abs_nonneg _) hC,fun i z hz => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh i z hz) (abs_nonneg _)

theorem Valid.add (h : o.Valid v K) (g : o.Valid v U) : o.Valid v (fun z => K z + U z) := by
  obtain ⟨C,hC,hh⟩ := h
  obtain ⟨D,hD,hd⟩ := g
  refine ⟨C+D,add_nonneg hC hD,fun i z hz => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hh i z hz) (hd i z hz))

theorem Generated.valid (h : o.Generated v K) (hv : v ≤ 1) : o.Valid v K := by
  induction h with
  | basic a => exact o.raw_valid hv a
  | add _ _ h1 h2 => exact h1.add h2
  | scale a _ h1 => exact h1.scale a
  | limit hc _ hb hl =>
    exact ⟨_,hc,fun i z hz => le_of_tendsto (hl i z hz).abs (.of_forall fun n => hb n i z hz)⟩

theorem Generated.zero (o : Offsets) (v : ℝ) : o.Generated v (fun _ => 0) := by
  simpa only [zero_mul] using (Generated.basic (o := o) (v := v) 0).scale 0

theorem Generated.sum {F : ℕ → ℝ → ℝ} (h : ∀ n, o.Generated v (F n)) (N : ℕ) :
    o.Generated v (fun z => ∑ n ∈ Finset.range N, F n z) := by
  induction N with
  | zero => simpa using Generated.zero o v
  | succ N ih => simpa only [Finset.sum_range_succ] using ih.add (h N)

end Offsets

end Quench.Tower
end
