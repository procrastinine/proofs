import Kpz.ThermalCurrent.VertexLaurentList

/-!
# Uniformity in the number of earlier registers

The relevant size is the sum of squared relative widths. In particular
it is harmless for the same level to occur many times, provided the
sum over all occurrences is sufficiently small.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot


def mass (l : List ℕ) (t : ℕ) := (l.map fun s => ((s:ℝ)/t)^2).sum

lemma mass_nonneg (l : List ℕ) (t : ℕ) : 0 ≤ mass l t :=
  List.sum_nonneg (by simp only [List.forall_mem_map]; exact fun _ _ => sq_nonneg _)

lemma mass_cons (s t : ℕ) (l : List ℕ) : mass (s::l) t = ((s:ℝ)/t)^2 + mass l t :=
  rfl

lemma cost_ratio {u : ℝ} (hu : 1 ≤ u) (h : ℝ) :
    coefficientCost h u ≤ coefficientCost h 1 * u := by
  unfold coefficientCost
  rw [abs_one,abs_of_nonneg (by linarith : 0 ≤ u)]
  nlinarith [mul_nonneg (abs_nonneg h) (sub_nonneg.mpr hu),
    mul_nonneg (by unfold Quadratic.size; positivity : 0 ≤ Quadratic.size h) (sub_nonneg.mpr hu)]

variable [NeZero d] {u e : ℝ}
    (T : Ladder V h)

lemma normalized_centered (hu : 1 ≤ u) (he : 0 < e) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Centered (coefficients (normalized (T.register s) u (s/(u*t))))
      (coefficientCost h 1) (e*((s:ℝ)/t/e)) := by
  rw [normalized_coeff]
  have h₁ : 0 < u := by linarith
  have h₂ : 0 < (t:ℝ) := by exact_mod_cast ht
  have hx : 0 ≤ (s:ℝ) / (u*t) := by positivity
  have hu' := gate_centered (T.register s) u hs hx
  refine ⟨hu'.start,hu'.center,fun k i j => (hu'.bound k i j).trans ?_⟩
  have h₃ := coefficientCost_pos h u
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (mul_le_mul_of_nonneg_right (cost_ratio hu h) hx).trans_eq ?_
  field_simp

lemma old_size (hu : 1 ≤ u) (he : 0 < e) (ht : 1 ≤ t)
    (l : List ℕ) (hl : ∀ s ∈ l, 1 ≤ s) (hm : mass l t ≤ e^2) :
    Size (coefficients (oldSeries T u (u*t) l)) (coefficientCost h 1) e
      (mass l t / e^2) := by
  induction l with
  | nil =>
    have h₀ : coefficients (oldSeries T u (u*t) []) = empty (Carrier T []) d := by
      funext k
      exact PowerSeries.coeff_one _
    rw [h₀,show mass [] t = 0 from rfl,zero_div]
    exact Size.empty
  | cons s l ih =>
    rw [mass_cons] at hm ⊢
    have hm' : mass l t ≤ e^2 := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hm
    have hd : (s:ℝ) / t / e ≤ 1 := by
      rw [div_le_one he]
      nlinarith [mass_nonneg l t]
    have hr : mass l t / e^2 ≤ 1 := (div_le_one (by positivity)).mpr hm'
    have hb := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hm'
    rw [add_div,← div_pow,add_comm]
    have hf := normalized_centered T hu he (hl s (by simp)) ht
    exact hb.append (fuse_append _ hf.start) hf (coefficientCost_pos _ _) he
      (by positivity) hd hr

omit [NeZero d] in
lemma old_commute (a : Fin N) (u w : ℝ) (l : List ℕ) (k : ℕ) :
    Commute (coeff k (oldSeries T u w l)) (pair (oldSpin T a l) (V.T a)) := by
  induction l generalizing k with
  | nil =>
    rw [oldSeries,PowerSeries.coeff_one]
    split
    · exact Commute.one_left _
    exact Commute.zero_left _
  | cons s l ih => exact fuse_rotates ih (normalized_invariant _ _ _ a) k

omit [NeZero d] in
lemma old_herm (a : Fin N) (l : List ℕ) : (oldSpin T a l)ᴴ = oldSpin T a l := by
  induction l with
  | nil => exact conjTranspose_zero
  | cons s l ih =>
    change (pair (oldSpin T a l) ((T.register s).T a))ᴴ = pair _ _
    rw [pair,auxHom_apply,siteHom_apply,conjTranspose_add,conjTranspose_kronecker,
      conjTranspose_kronecker,conjTranspose_one,conjTranspose_one,ih,(T.register s).hermT]

end Laurent
end Kpz.ThermalCurrent
