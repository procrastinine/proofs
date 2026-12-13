import Kpz.Profile.WaveSite
import Kpz.LaxFamily.PermCoherent

/-!
# Exact Casimir drift through a fresh site

Write V for conjugation of an auxiliary observable by the unitary gate.
Its commutator with a total generator is the image of its original
commutator. Subtracting the site commutator and evaluating the mixed
term with the one-site formulas leaves a negative quadratic drift.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily
variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable {A : Rep S.𝔤 α} {c c₀ W : ℝ}
variable {R : Matrix (α × Fin d) (α × Fin d) ℂ}

lemma dimension_pos (hS : IsDefiningSU S) : 0 < N := by
  have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
  exact_mod_cast (show 0 < (N:ℝ) by nlinarith [hS.card])

lemma dimension_real (S : Kpz.LaxFamily.Setting N d) : 0 < (d:ℝ) := by
  have hd := S.two_le
  exact_mod_cast (show 0 < d by omega)

lemma image_pair (R : Matrix (α × Fin d) (α × Fin d) ℂ) (Y : Matrix α α ℂ)
    (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    pair (vcj R Y) X = (d:ℝ)*pair Y (vadj R X) := by
  unfold pair
  rw [trace_vcj,Fintype.card_fin,← Complex.ofReal_natCast,Complex.re_ofReal_mul]

lemma image_energy [NeZero d] (hu : R*Rᴴ = 1) (Y : Matrix α α ℂ) :
    hn (vcj R Y)^2 = (d:ℝ)*hn Y^2 := by
  rw [← pair_self,image_pair,vadj_apply,vcj_apply,← Matrix.mul_assoc R,
    ← Matrix.mul_assoc R,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one,
    trR_kron_one,pair_self]

lemma site_pullback (hu : R*Rᴴ = 1) (Y : Matrix α α ℂ) (t : Matrix (Fin d) (Fin d) ℂ) :
    vadj R (adM (1 ⊗ₖ t) (vcj R Y)) = adM (vadj R (1 ⊗ₖ t)) Y := by
  rw [vadj_apply,adM_apply'',vcj_apply,Matrix.mul_sub,Matrix.sub_mul,trR_sub,
    adM_apply'',vadj_apply,← trR_mul_kron,← trR_kron_mul]
  congr 2
  · simp only [Matrix.mul_assoc,hu,Matrix.mul_one]
  · simp only [← Matrix.mul_assoc,hu,Matrix.one_mul]

lemma act_single (A : Rep S.𝔤 α) (b : Fin N) :
    A.act (Pi.single b 1) = A.T b := by
  simp [Rep.act,Pi.single_apply]

lemma site_partial (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1) (b : Fin N) :
    vadj (Rof A 2 c₀ W 0) (1 ⊗ₖ S.V.T b) = ((W⁻¹:ℝ):ℂ) • A.T b := by
  have h := ((lfOnesite N d S α A 2 c₀ W hw hz).2.2.1 (Pi.single b 1) 0).2
  rw [act_single,act_single,hS.cV b,hS.Cadj (dimension_pos hS)] at h
  rw [vadj_apply,h]
  have hd := dimension_real S
  congr 2
  field_simp
  ring

lemma auxiliary_partial (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    {Y : Matrix α α ℂ} (hc : A.cas Y = (c:ℂ) • Y) :
    trR (vcj (Rof A 2 c₀ W 0) Y) = ((1-c/(d*W):ℝ):ℂ) • Y := by
  rw [vcj_apply,(lfOnesite N d S α A 2 c₀ W hw hz).1 Y,
    hS.cV ⟨0,dimension_pos hS⟩,hc,smul_smul,← Complex.ofReal_mul]
  have he : 2^2*(1/(2*d))/(2*W)*c = c/((d:ℝ)*W) := by
    have hd := dimension_real S
    field_simp
  rw [he,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]

private lemma squared_difference (X Y : Matrix α α ℂ) :
    hn (X-Y)^2 = hn X^2 - 2*pair X Y + hn Y^2 := by
  rw [← pair_self,pair_sub_left,pair_sub,pair_sub,pair_symm Y X,pair_self,pair_self]
  ring

lemma image_commutator [NeZero d] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    (Y : Matrix α α ℂ) (b : Fin N) :
    let V := vcj (Rof A 2 c₀ W 0)
    hn (adM (A.T b ⊗ₖ 1) (V Y))^2 =
      (d:ℝ)*(1-2/W)*hn (adM (A.T b) Y)^2 + hn (adM (1 ⊗ₖ S.V.T b) (V Y))^2 := by
  intro V
  have hu := Rof_unitary A 2 c₀ W 0 (by positivity) hz
  have h := vcj_adM hu.1 hu.2 (fun b => Rof_comm_of A _ _ _ _ _ (Xof_comm_E A b)) b Y
  have he : adM (A.T b ⊗ₖ 1) (V Y) =
      V (adM (A.T b) Y) - adM (1 ⊗ₖ S.V.T b) (V Y) := by
    unfold V
    rw [h]
    simp only [adM_apply'',Matrix.add_mul,Matrix.mul_add]
    abel
  rw [he,squared_difference]
  unfold V
  rw [image_energy hu.2,image_pair,site_pullback hu.2,site_partial hS hw hz]
  have hs : adM (((W⁻¹:ℝ):ℂ) • A.T b) Y = ((W⁻¹:ℝ):ℂ) • adM (A.T b) Y := by
    rw [adM_apply'',adM_apply'',Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  rw [hs,pair_smul,pair_self]
  ring

/-- For the convention Tr(tₐtᵦ) = δₐᵦ/2 and W = n²/4 the drift
per step is −c²/(dW²). The unnormalized image has mass d. -/
theorem exact_drift [NeZero d] (hS : IsDefiningSU S) (hw : 0 < W)
    (hz : Zof A 2 c₀ * Zof A 2 c₀ = (W:ℂ) • 1)
    {Y : Matrix α α ℂ} (hy : hn Y = 1) (hc : A.cas Y = (c:ℂ) • Y) :
    let X := vcj (Rof A 2 c₀ W 0) Y
    pair X (liftLin A.casL X) = (d:ℝ)*c-c^2/W^2 := by
  intro X
  have hu := Rof_unitary A 2 c₀ W 0 (by positivity) hz
  rw [lifted_form]
  unfold X
  simp_rw [image_commutator hS hw hz]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,energy A hc,site_energy hS,
    image_energy hu.2,auxiliary_partial hS hw hz hc,hn_smul,Complex.norm_real,
    Real.norm_eq_abs,hy,mul_one,sq_abs]
  have hd := dimension_real S
  field_simp
  ring

end Kpz.Profile.Casimir
