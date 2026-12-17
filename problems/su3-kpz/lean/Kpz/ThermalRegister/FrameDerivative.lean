import Kpz.ThermalRegister.FrameEnergy

/-!
# The derivative of the centered frame

When a derivative is expressed using centered operators, its scalar
spin term has the favorable sign. Only the product of a derivative
and a centered operator needs to be estimated.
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

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {p : One N}

variable (i : Fin (Sec.k+1)) {H W : Matrix α α ℂ}
  (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
  (ha : 0 < N*A.cT)

include he in
lemma dual_value : e (DualSectors.perm (A:=A) Sec i) = e i := by
  obtain ⟨Y,hY⟩ := sector_witness Sec i
  have hz := he (DualSectors.perm (A:=A) Sec i) Yᴴ
  rw [DualSectors.perm_star,A.cas_conjTranspose,he,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal] at hz
  exact Complex.ofReal_injective (smul_left_injective ℂ
    (show (Sec.P i Y)ᴴ ≠ 0 by simpa) hz.symm)

lemma dual_defect (hh : Hᴴ=H) :
    defect (A:=A) Sec (DualSectors.perm (A:=A) Sec i) H = defect (A:=A) Sec i H := by
  rw [defect,← defect_star]
  symm
  refine Fintype.sum_equiv (Equiv.prodComm α α) _ _ fun p => ?_
  have hm (Y : Matrix α α ℂ) : pairing H Yᴴ = star (pairing H Y) := by
    rw [pairing_swap,pairing,pairing,hh,Matrix.trace_mul_comm]
  rw [centered,centered,Equiv.prodComm_apply,← unit_star,DualSectors.perm_star,hm,
    conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
    conjTranspose_sub,conjTranspose_smul,conjTranspose_one,star_star,conjTranspose_conjTranspose]

include he ha

lemma frame_spin_linear (v : Fin N → ℂ) :
    frame (Sec.P i) (A.lc v) =
      ((intensity (A:=A) Sec i*(1-e i/(2*(N*A.cT))):ℝ):ℂ) • A.lc v := by
  have ht (b : Fin N) : frame (Sec.P i) (A.T b) =
      ((intensity (A:=A) Sec i*(1-e i/(2*(N*A.cT))):ℝ):ℂ) • A.T b := by
    simpa only [Rep.act_single_smul,Complex.ofReal_one,one_smul] using
      frame_spin he ha i (Pi.single b 1)
  rw [A.lc_apply,map_sum,Finset.smul_sum]
  exact sum_congr rfl fun b _ => by rw [map_smul,ht,smul_comm]

lemma frame_derivative (H : Matrix α α ℂ) (v : Fin N → ℂ) :
    ∑ p, adM (A.lc v) (Sec.P i (unit p))ᴴ * centered (A:=A) Sec i H p =
      ((intensity (A:=A) Sec i*(e i/(2*(N*A.cT))):ℝ):ℂ) • A.lc v -
        adM (A.lc v) (Sec.P i H)ᴴ := by
  have ht : ∑ p, adM (A.lc v) (Sec.P i (unit p))ᴴ * Sec.P i (unit p) =
      ((intensity (A:=A) Sec i*(e i/(2*(N*A.cT))):ℝ):ℂ) • A.lc v := by
    simp only [ad_apply,sub_mul,sum_sub_distrib,Matrix.mul_assoc (A.lc v)]
    rw [← Finset.mul_sum,frame_unital,mul_smul_comm,Matrix.mul_one,
      ← frame_apply,frame_spin_linear i he ha]
    rw [← sub_smul,← Complex.ofReal_sub]
    congr 2
    ring
  simp only [centered,mul_sub,mul_smul_comm,Matrix.mul_one,sum_sub_distrib,ht]
  rw [← frame_mean_star,map_sum]
  simp only [map_smul]

omit he ha in
lemma weighted_pair (b s : ℝ) (X Y : Matrix α α ℂ) :
    2*b*s*ip X Y ≤ b^2*hn X^2 + s^2*hn Y^2 := by
  have hp := sq_nonneg (hn ((b:ℂ) • X - (s:ℂ) • Y))
  rw [sq_sub,ip_scale,ip_scale',hn_smul,hn_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at hp
  linarith

lemma half_derivative (B : Rep S.𝔤 (Fin N))
    (hw : B.act x*B.act x*B.act x=B.act x) (a : Fin N) (H W : Matrix α α ℂ)
    {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    -(2*b*s*ip (up A B x a * W) (adM (up A B x a) (Sec.P i H)ᴴ * W)) ≤
      b^2 * (e i * intensity (A:=A) Sec i * hn (up A B x a * W)^2) +
      s^2 * ip W (defect (A:=A) Sec i H * W) := by
  let T := up A B x a
  let V := T * W
  have hh := sum_le_sum (s:=univ) fun p _ =>
    weighted_pair b s ((adM T (Sec.P i (unit p))ᴴ)ᴴ * V) (centered (A:=A) Sec i H p * W)
  simp only [ip_left,conjTranspose_conjTranspose,← Matrix.mul_assoc (adM T _),
    sum_add_distrib,← Finset.mul_sum,← ip_sum',← Finset.sum_mul,
    defect_energy] at hh
  have hq := frame_derivative i he ha H (posGrade (B.act x) *ᵥ axis a)
  change ∑ p, adM T (Sec.P i (unit p))ᴴ * centered (A:=A) Sec i H p =
      ((intensity (A:=A) Sec i*(e i/(2*(N*A.cT))):ℝ):ℂ) • T -
        adM T (Sec.P i H)ᴴ at hq
  rw [hq,sub_mul,smul_mul_assoc,ip_sub',ip_scale',show T*W=V from rfl,ip_self] at hh
  have hp : 0 ≤ 2*b*s*(intensity (A:=A) Sec i*(e i/(2*(N*A.cT)))*hn V^2) := by
    have := intensity_pos (A:=A) Sec i
    have := eigen_nonneg he i
    positivity
  have hd := mul_le_mul_of_nonneg_left (row_gradient i he B hw a V) (sq_nonneg b)
  change -(2*b*s*ip V (adM T (Sec.P i H)ᴴ * W)) ≤
    b^2 * (e i * intensity (A:=A) Sec i * hn V^2) + _
  unfold T at hh ⊢
  linarith only [hp,hh,hd]

lemma defect_derivative (B : Rep S.𝔤 (Fin N))
    (hw : B.act x*B.act x*B.act x=B.act x) (a : Fin N) (hh : Hᴴ=H) (W : Matrix α α ℂ)
    {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    b*s*ip (up A B x a * W) (adM (up A B x a) (defect (A:=A) Sec i H) * W) ≤
      b^2 * (e i * intensity (A:=A) Sec i * hn (up A B x a * W)^2) +
      s^2 * ip W (defect (A:=A) Sec i H * W) := by
  let j := DualSectors.perm (A:=A) Sec i
  have h₁ := half_derivative i he ha B hw a H W hb hs
  have h₂ := half_derivative j he ha B hw a H W hb hs
  have hj : Sec.P j H = (Sec.P i H)ᴴ := by
    rw [← DualSectors.perm_star (A:=A) Sec i,hh]
  have hd : intensity (A:=A) Sec j = intensity (A:=A) Sec i := by
    rw [intensity,intensity,DualSectors.perm_dim]
  rw [hj,conjTranspose_conjTranspose,dual_value i he,hd,dual_defect i hh] at h₂
  have h₀ (Z : Matrix α α ℂ) : adM Z 1 = 0 := by rw [ad_apply,Matrix.mul_one,Matrix.one_mul,sub_self]
  have hr : adM (up A B x a) (defect (A:=A) Sec i H) =
      0-adM (up A B x a) (Sec.P i H)ᴴ - adM (up A B x a) (Sec.P i H) := by
    rw [defect_expand,map_add,map_sub,map_sub,map_smul,map_smul,h₀,smul_zero,smul_zero,
      add_zero]
  rw [hr,sub_mul,sub_mul,Matrix.zero_mul,ip_sub',ip_sub',
    show ip (up A B x a * W) 0 = 0 by simp [ip,pairing]]
  linarith only [h₁,h₂]

end Casimir

end Kpz.ThermalRegister
