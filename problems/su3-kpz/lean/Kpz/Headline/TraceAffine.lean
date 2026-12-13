import Kpz.Profile.WaveUniformClassical

/-!
# Translation and dilation of the classical row cost

A positive affine change of rapidity changes all Lax factors by the same
scalar after reparametrizing the spectral variable. Thus it leaves every
refactorization intact and multiplies squared charge distances by the
square of the dilation.
-/

noncomputable section
open Matrix MeasureTheory

namespace Kpz.Profile

def RowLabel.affine (a : RowLabel) {c : ℝ} (hc : 0 < c) (b : ℝ) : RowLabel :=
  ⟨c*a.v+b,c*a.r,mul_pos hc a.positive⟩

lemma RowLabel.factor_affine {d : Type} [DecidableEq d]
    (a : RowLabel) {c : ℝ} (hc : 0 < c) (b : ℝ) (P : Matrix d d ℂ) (z : ℂ) :
    (a.affine hc b).factor P z =
      (c : ℂ) • a.factor P ((z+b)/c) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have he : z-(a.affine hc b).upper = (c : ℂ)*((z+b)/c-a.upper) := by
    simp only [affine,upper,Complex.ofReal_add,Complex.ofReal_mul]
    field_simp
    ring
  rw [factor,factor,he,root_gap,root_gap,smul_add,smul_smul,smul_smul]
  simp only [affine,Complex.ofReal_mul]
  congr 2
  ring

namespace Scatter

variable {α d : Type} [Fintype d] [DecidableEq d]
  {s : α → RowLabel} {L M : List α} {T : (α → Plane d) → α → Plane d} {c : ℝ}

lemma product_affine (s : α → RowLabel) (hc : 0 < c) (b : ℝ)
    (L : List α) (p : α → Plane d) (z : ℂ) :
    product (fun i => (s i).affine hc b) L p z =
      ((c : ℂ)^L.length) • product s L p ((z+b)/c) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [product_cons,product_cons,RowLabel.factor_affine,ih,smul_mul_assoc,
      mul_smul_comm,smul_smul,List.length_cons,pow_succ']

theorem Reorders.affine (h : Reorders s L M T) (hc : 0 < c) (b : ℝ) :
    Reorders (fun i => (s i).affine hc b) L M T := by
  refine ⟨h.perm,h.fixed,fun p z => ?_⟩
  rw [product_affine,product_affine,h.factors,h.perm.length_eq]

theorem Reorders.translate (h : Reorders s L M T) (b : ℝ) :
    Reorders (fun i => ⟨(s i).v+b,(s i).r,(s i).positive⟩) L M T := by
  simpa only [RowLabel.affine,one_mul] using h.affine zero_lt_one b

omit [DecidableEq d] in
lemma charge_affine (s : α → RowLabel) (hc : 0 < c) (b : ℝ)
    (q : Matrix d d ℂ) (L : List α) (p : α → Plane d) :
    charge (fun i => (s i).affine hc b) q L p = c*charge s q L p := by
  induction L with
  | nil => simp [charge]
  | cons i L ih =>
    simp only [charge,List.map_cons,List.sum_cons,RowLabel.affine,mul_add,mul_assoc] at *
    rw [ih]

omit [DecidableEq d] in
lemma classicalCost_affine [Fintype α] [DecidableEq α] (ν : α → Measure (Plane d))
    [∀ i, IsProbabilityMeasure (ν i)] (s : α → RowLabel) (hc : 0 < c) (b : ℝ)
    (q : Matrix d d ℂ) (L M : List α) (T : (α → Plane d) → α → Plane d) :
    classicalCost ν (fun i => (s i).affine hc b) q L M T = c^2*classicalCost ν s q L M T := by
  unfold classicalCost
  simp_rw [charge_affine,← mul_sub,mul_pow]
  rw [integral_const_mul]
  ring

end Scatter

namespace UniformColour.Certificate.Angular.RankOne

open Scatter

variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n} {c : ℝ}

def moved (c b : ℝ) (F : Ω → ℝ × ℝ → ℂ) (y : Ω) (z : ℝ × ℝ) :=
  F y (c*z.1,c*z.2+b)

theorem Classical.affine (h : Classical μ F Q) {s : Fin m → RowLabel} {L M : List (Fin m)}
    (hn : (L ++ M).Nodup) (hs : Function.Injective (fun i => (s i).v))
    (hw : ∀ i, (s i).r ≤ 1) (hc : 0 < c) (b : ℝ) (hw' : ∀ i, c*(s i).r ≤ 1) :
    Integrable (fun y => ‖signal F s L y - signal F s M y‖^2) μ ∧
    Integrable (fun y => ‖signal (moved c b F) s L y - signal (moved c b F) s M y‖^2) μ ∧
    (∫ y, ‖signal (moved c b F) s L y - signal (moved c b F) s M y‖^2 ∂μ) =
      c^2 * ∫ y, ‖signal F s L y - signal F s M y‖^2 ∂μ := by
  have hsep : Separated s (L++M) := hn.imp (fun h => hs.ne h)
  have hν : Invariant (fun _ : Fin m => lineLaw n) := fun _ => orbitLaw_invariant _
  obtain ⟨T,hT,_⟩ := permute_exists _ hν List.perm_append_comm hsep
  have hs' : Function.Injective (fun i => c*(s i).v+b) := by
    intro i j he
    exact hs (mul_left_cancel₀ hc.ne' (add_right_cancel he))
  obtain ⟨hi,he⟩ := h m s L M hn hs hw hT
  obtain ⟨hi',he'⟩ := h m _ L M hn hs' hw' (hT.affine hc b)
  rw [classicalCost_affine] at he'
  refine ⟨hi,hi',he'.trans ?_⟩
  rw [he]
  ring

end UniformColour.Certificate.Angular.RankOne

end Kpz.Profile
