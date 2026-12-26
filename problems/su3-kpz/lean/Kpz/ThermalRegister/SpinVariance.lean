import Kpz.ThermalRegister.SpinMean

/-!
# A variance bound at real rapidity

Controlling derivatives of the tensor projections makes the
rotation of site spins quantitative. This gives a lower bound
on the second moment at small input Casimir, in terms of the
smallest rotation angle on an edge.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {I : Type} [Fintype I] {P : PairSpectrum A S.V I}
  {root : I} {z : ℝ → I → ℂ} (h : P.Labels root z)

lemma weight_small {L : ℝ} (hL : 0 ≤ L) (hb : N*S.V.cT*(N*A.cT) ≤ L^2)
    (Z : PairM α (Fin d)) :
    ip (Xof A * Z) Z ≤ L * hn Z^2 := by
  rw [sq,← mul_assoc]
  exact (ip_upper _ _).trans (mul_le_mul_of_nonneg_right (hn_le_of_sq_le hL
    ((mixed_left A Z).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))) (hn_nonneg _))

lemma variance_from_test (hr : Rotates R A S.V) (hX : Commute R.R (Xof A))
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X) {γ : ℝ} (hγ : 0 ≤ γ)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) (hne : Y ≠ 0)
    (hw : 2 * ip (Xof A * vcj R.R Y) (increment A (e i) (vcj R.R Y)) ≤
      -(γ*hn (adM (Xof A) (auxHom α _ Y))^2)) :
    S.V.cT*(γ*e i)^2 ≤ 4*(N*A.cT)*second (chain (A:=A) Sec R) e i := by
  have he : A.cas Y = (e i:ℂ) • Y := by simpa only [hy] using hc i Y
  let F := adM (Xof A) (auxHom α _ Y)
  let W := Xof A * vcj R.R Y
  let H := increment A (e i) (vcj R.R Y)
  have ht : (γ*hn F^2)^2 ≤ 4 * (hn W^2 * hn H^2) := by
    have hh : γ*hn F^2 ≤ -(2 * ip W H) := le_neg.mpr hw
    apply (pow_le_pow_left₀ (mul_nonneg hγ (sq_nonneg _)) hh 2).trans
    rw [neg_sq,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left (ip_sq _ _) (by norm_num)
  unfold F W H at ht
  rw [pair_gradient A Y he,weighted_norm hX,second_eq hr hc i Y hy] at ht
  have hp : 0 < hn Y := lt_of_le_of_ne (hn_nonneg _) (fun hh => hne (hn_eq_zero hh.symm))
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have := S.cV_pos
  apply le_of_mul_le_mul_right _ (show 0 < S.V.cT * ((d:ℝ)*hn Y^2)^2 by positivity)
  convert ht using 1 <;> ring

variable {r γ u : ℝ} (hr : 0 < r) (hg : GradientBound P r)

include hr hg

/-- On the edges the gate rotates by at least a fixed fraction of the angle. At small
Casimir this controls the whole gradient. -/
theorem rotation_test (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hedge : ∀ ⦃i j⦄, P.graph.Adj i j → γ*(4*u^2+(P.x i-P.x j)^2) ≤ 4*(P.x i-P.x j)^2)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y)
    (hsmall : 1024 * (N*S.V.cT) * e i ≤ (γ*r)^2) :
    4*ip (rotatedGradient (spectralGate h u) A Y) (adM (Xof A) (auxHom α _ Y)) ≤
      (4-3/2*γ)*hn (adM (Xof A) (auxHom α _ Y))^2 := by
  obtain ⟨G,hG⟩ : ∃ G, G = adM (Xof A) (auxHom α (Fin d) Y) := ⟨_,rfl⟩
  let H (k : I) := ∑ b, adM (P.P k) (current A Y b) * siteR S.V b
  have hr₂ := sq_pos_of_pos hr
  have h₁ : ip (P.op (z u) * G * (P.op (z u))ᴴ) G ≤
      (1-γ/2)*hn G^2 + γ/2*(∑ k, ∑ j, hn (H k * P.P j)^2) := by
    rw [rotated_diagonal P,← sum_blocks P G,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h₀ : 0 ≤ γ/2*hn (H k * P.P j)^2 := by positivity
    by_cases hkj : k = j
    · subst k
      rw [hG,gradient_diagonal]
      simpa [hn] using h₀
    by_cases he : P.graph.Adj k j
    · rw [label_ratio h u he]
      have h₂ := phase_re (sub_ne_zero.mpr (h.gaps he)) u
      have hx : 0 < 4*u^2+(P.x k-P.x j)^2 :=
        add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr (h.gaps he)))
      have h₃ : γ/2 ≤ 1-(phase (P.x k-P.x j) u).re := by
        apply le_of_mul_le_mul_left _ hx
        rw [h₂]
        linarith [hedge he]
      exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
        (le_add_of_nonneg_right h₀)
    have hb : P.P k * G * P.P j = H k * P.P j := by
      rw [hG]; exact gradient_block P Y hkj he
    have hz : (z u k * star (z u j)).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,norm_star,label_norm h,label_norm h,one_mul]
    rw [hb]
    exact (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans_eq (by ring)
  have h₂ : 512*(∑ k, ∑ j, hn (H k * P.P j)^2) ≤ γ^2*hn G^2 := by
    apply le_of_mul_le_mul_left _ hr₂
    have h₃ := loose_blocks hg hc i Y hy
    rw [← hG] at h₃
    have h₄ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (hn G))
    change r^2*(∑ k, ∑ j, hn (H k * P.P j)^2) ≤ _ at h₃
    linarith only [h₃,h₄]
  have h₃ : 16*hn (rotationTail A (P.op (z u)) Y) ≤ γ*hn G := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (hn_nonneg _))
      (mul_nonneg hγ (hn_nonneg _)) two_ne_zero).mp
    apply le_of_mul_le_mul_left _ hr₂
    have h₃ := rotation_tail h hg hc i Y hy u
    rw [← hG] at h₃
    have h₄ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (hn G))
    linarith only [h₃,h₄]
  have h₄ : ip (rotationTail A (P.op (z u)) Y * (P.op (z u))ᴴ) G ≤
      hn (rotationTail A (P.op (z u)) Y)*hn G := by
    refine (ip_upper _ _).trans_eq ?_
    rw [hn_mul_unitary_right (by rw [conjTranspose_conjTranspose]; exact (h.unitary u).1)]
  have h₅ := mul_le_mul_of_nonneg_right h₃ (hn_nonneg G)
  rw [← hG,rotated_split,← hG,ip_add]
  have h₆ : γ*(γ^2*hn G^2) ≤ γ*hn G^2 := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hγ hγ₁)) hγ
  have h₇ := mul_le_mul_of_nonneg_left h₂ hγ
  have h₈ : 0 ≤ γ*hn G^2 := by positivity
  nlinarith only [h₁,h₄,h₅,h₆,h₇,h₈]

theorem quadratic_test (hγ : 0 ≤ γ) {L : ℝ} (hL : 0 ≤ L) (hb : N*S.V.cT*(N*A.cT) ≤ L^2)
    (hlarge : 128 * (N*S.V.cT) * L ≤ γ*r^2) (Y : Matrix α α ℂ) :
    8 * ∑ b, ip (Xof A * change (spectralGate h u) S.V Y b)
        (change (spectralGate h u) S.V Y b) ≤ γ*hn (adM (Xof A) (auxHom α _ Y))^2 := by
  have hh := sum_le_sum (s:=univ) fun b _ =>
    weight_small hL hb (change (spectralGate h u) S.V Y b)
  rw [← Finset.mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [mul_left_comm,mul_left_comm (r^2) L]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (spectral_change h hg u Y) hL)
    (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  exact (show 8*(L*(16*(N*S.V.cT)*hn (adM (Xof A) (auxHom α _ Y))^2)) =
    128 * (N*S.V.cT) * L * hn (adM (Xof A) (auxHom α _ Y))^2 by ring).le.trans
    ((mul_le_mul_of_nonneg_right hlarge (sq_nonneg _)).trans_eq (by ring))


/-- The bound applies in particular when the derivative scale is linear in the
width and the register Casimir is quadratic in the width. The number `γ` bounds the
rotation angle of the edges from below. -/
theorem small_variance (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hedge : ∀ ⦃i j⦄, P.graph.Adj i j → γ*(4*u^2+(P.x i-P.x j)^2) ≤ 4*(P.x i-P.x j)^2)
    (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (ha : 0 < N*A.cT) (hs : (16*(N*S.V.cT))^2 ≤ γ^2*(S.V.cT * (N*A.cT)))
    {L : ℝ} (hL : 0 ≤ L) (hb : N*S.V.cT*(N*A.cT) ≤ L^2)
    (hlarge : 128 * (N*S.V.cT) * L ≤ γ*r^2)
    (i : Fin (Sec.k+1)) (hsmall : 1024 * (N*S.V.cT) * e i ≤ (γ*r)^2) :
    S.V.cT*(γ*e i)^2 ≤ 4*(N*A.cT)*second (chain (A:=A) Sec (spectralGate h u)) e i := by
  have hr' := spectral_rotates h u
  have hx := spectral_mixed h u
  have ha' : A.cT ≠ 0 := fun h₀ => by rw [h₀,mul_zero] at ha; exact lt_irrefl _ ha
  obtain ⟨z₀,hz⟩ := mixed_coefficient hr' Sec ha'
  obtain ⟨Y,hy⟩ := sector_witness Sec i
  have he : Sec.P i (Sec.P i Y) = Sec.P i Y := Sec.P_idem i Y
  have he' : A.cas (Sec.P i Y) = (e i:ℂ) • Sec.P i Y := by simpa only [he] using hc i (Sec.P i Y)
  apply variance_from_test hr' hx hc hγ i _ he hy
  rw [weight_contract hr' hx hz _ he']
  have h₁ := rotation_test h hr hg hγ hγ₁ hedge hc i _ he hsmall
  have h₂ := quadratic_test h hr hg (u:=u) hγ hL hb hlarge (Sec.P i Y)
  have h₃ := mixed_lower hr' hx hz ha (δ:=γ/16) (by positivity)
    (by rw [div_pow]; linarith only [hs])
  have h₄ := mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (eigen_nonneg hc i) (by positivity : 0 ≤ (d:ℝ)*hn (Sec.P i Y)^2))
  have h₅ : (1-γ/16)*S.V.cT*(e i*((d:ℝ)*hn (Sec.P i Y)^2)) =
      (1-γ/16)*hn (adM (Xof A) (auxHom α (Fin d) (Sec.P i Y)))^2 := by
    rw [pair_gradient A _ he']; ring
  rw [h₅] at h₄
  linarith only [h₁,h₂,h₄]

end Casimir

end Kpz.ThermalRegister
