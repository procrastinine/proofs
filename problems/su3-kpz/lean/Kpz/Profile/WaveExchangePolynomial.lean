import Kpz.Profile.WaveExchangeEvaluate

/-!
# Extending the compression equation by polynomial identities
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open Kpz.Rows.Gate

namespace PolyBound
variable {m n : ℕ} {f g : ℝ → ℂ}

lemma on_set (hf : PolyBound m f) (hg : PolyBound n g) {S : Set ℝ} (hS : S.Infinite)
    (he : ∀ x ∈ S, f x = g x) : ∀ x, f x = g x := by
  obtain ⟨p,_,hp⟩ := hf
  obtain ⟨q,_,hq⟩ := hg
  have h : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (hS.image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨x,hx,rfl⟩
    exact (hp x).trans ((he x hx).trans (hq x).symm)
  intro x
  rw [← hp,← hq,h]

lemma on_strip (hf : PolyBound m f) (hg : PolyBound n g)
    (he : ∀ x, |x| < 1 → f x = g x) : ∀ x, f x = g x :=
  hf.on_set hg (Set.Ioo_infinite (by norm_num : (-1:ℝ)<1))
    fun x h => he x (abs_lt.mpr h)

lemma on_tail (hf : PolyBound m f) (hg : PolyBound n g)
    (he : ∀ᶠ n : ℕ in atTop, f n = g n) : ∀ x, f x = g x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  apply hf.on_set hg ((Set.Ici_infinite N).image (Nat.cast_injective (R := ℝ)).injOn)
  rintro _ ⟨k,hk,rfl⟩
  exact hN k hk

end PolyBound

lemma stripDen_poly (d s : ℕ) :
    PolyBound (2*(d*s)*(poles d s).card) (fun x : ℝ => stripDen d s x) :=
  (poleProduct_bound _ PolyBound.parameter).pow _

lemma stripDen_small {x : ℝ} (hx : |x| < 1) : stripDen d s x ≠ 0 := by
  apply pow_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  have h := poles_gap hr
  change (r:ℂ)+x ≠ 0
  rw [← Complex.ofReal_add,Ne,Complex.ofReal_eq_zero]
  intro he
  rw [eq_neg_of_add_eq_zero_left he,abs_neg] at h
  exact hx.not_ge h

lemma stripDen_large (d s : ℕ) : ∀ᶠ n : ℕ in atTop, stripDen d s (n:ℝ) ≠ 0 := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ r ∈ poles d s, -r < (n:ℝ) :=
    (eventually_all_finset _).mpr fun r _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [h] with n hn
  apply pow_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  rw [← Complex.ofReal_add,Ne,Complex.ofReal_eq_zero]
  exact ne_of_gt (by linarith [hn r hr])

namespace RectangleModule

variable (R : RectangleModule κ d a s) {n : ℕ} {D : ℝ → Matrix κ κ ℂ}

lemma residue_poly (hD : MatrixBound n D) (p : Transfer d a) :
    MatrixBound n (fun t => R.residue p (D t)) := by
  apply MatrixBound.sub (((hD.mul_left (R.step p)).sub (hD.mul_right (R.step p))).const_smul _)
  intro i j
  simp only [Matrix.sum_apply]
  exact PolyBound.sum (F := fun k t =>
    ((R.X p.src k * D t - D t * R.X p.src k) * R.X k p.dst) i j)
    fun k => (((hD.mul_left _).sub (hD.mul_right _)).mul_right _) i j

lemma residue_scale (p : Transfer d a) (D : Matrix κ κ ℂ) (z : ℂ) :
    R.residue p (z • D) = z • R.residue p D := by
  simp only [residue,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,← Finset.smul_sum]
  rw [smul_comm (s:ℂ) z, ← smul_sub]

lemma extend_equation (hD : MatrixBound n D)
    (he : ∀ x : ℝ, |x| < 1 → ∃ M, R.TopEquation (x:ℂ) M ∧ D x = stripDen d s x • M)
    (x : ℝ) (hx : stripDen d s x ≠ 0) :
    R.TopEquation (x:ℂ) ((stripDen d s x)⁻¹ • D x) := by
  constructor
  · have hv (i : κ) : (D x *ᵥ R.ξ) i = stripDen d s x * R.ξ i := by
      refine (hD.mulVec (n := 0) (v := fun _ => R.ξ) (fun _ => PolyBound.const _) i).on_strip
        ((stripDen_poly d s).mul_const (R.ξ i)) ?_ x
      intro t ht
      obtain ⟨M,hM,h⟩ := he t ht
      rw [h,smul_mulVec,hM.1]
      rfl
    rw [smul_mulVec, show D x *ᵥ R.ξ = stripDen d s x • R.ξ by exact funext hv,inv_smul_smul₀ hx]
  intro p
  have hv : (x:ℂ) • (D x * R.step p) = R.residue p (D x) := by
    ext i j
    refine (PolyBound.parameter.mul ((hD.mul_right _) i j)).on_strip (R.residue_poly hD p i j) ?_ x
    intro t ht
    obtain ⟨M,hM,h⟩ := he t ht
    change ((t:ℂ) • (D t * R.step p)) i j = R.residue p (D t) i j
    rw [h,Matrix.smul_mul,residue_scale,smul_comm,hM.2]
  rw [Matrix.smul_mul,residue_scale,smul_comm,hv]

end RectangleModule


end Kpz.Profile.Scatter
