import Kpz.ModeExclusion.PulseCoincide

/-!
# Conditioning products at a left cut

Multiplying on the right by a vector supported in the past preserves
an identity tested against the past. This form of conditional
expectation allows the matrix factors to be noncommuting.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

lemma pair_shift {v : Hs d} (h : observe d v = pair d x y) (i : ℤ) :
    observe d (Sh i v) = pair d (Sh i x) (Sh i y) := by
  ext1 t
  have hs : Limited 1 (Sh (-i) t.val) := by
    refine Limited.extend (Sh (-i)).continuous (fun a L A hA => ?_) t.property
    rw [Sh_emb]
    exact Limited.localMatrix hA
  let t' : Test d := ⟨Sh (-i) t.val,hs⟩
  change ⟪t.val,Sh i v⟫_ℂ = _
  rw [inner_Sh]
  change observe d v t' = _
  rw [h]
  have hx := (Sh i).continuous.continuousAt.tendsto.comp (tendsto_EL_box x)
  have hy := (Sh i).continuous.continuousAt.tendsto.comp (tendsto_EL_box y)
  have hl := (continuous_eval_const t' : Continuous fun f : TraceSpace d => f t').tendsto (pair d x y)
  have hr := (continuous_eval_const t : Continuous fun f : TraceSpace d => f t).tendsto (pair d (Sh i x) (Sh i y))
  apply tendsto_nhds_unique (hl.comp (pair_tendsto (tendsto_EL_box x) (tendsto_EL_box y)))
  refine (hr.comp (pair_tendsto hx hy)).congr fun n => ?_
  simp only [Function.comp_apply]
  rw [←emb_toMat,←emb_toMat,Sh_emb,Sh_emb,pair_emb,pair_emb,observe_apply,observe_apply,
    ←Sh_emb,inner_Sh]

lemma test_local (x : Hs d) (a : ℤ) (A Y : Obs d L) (hA : ‖A‖ ≤ 1) :
    pair d x (emb a L Y) ⟨emb a L A,Limited.localMatrix hA⟩ =
      ⟪emb a L (A*Yᴴ),x⟫_ℂ := by
  let t : Test d := ⟨emb a L A,Limited.localMatrix hA⟩
  have h := pair_tendsto (tendsto_EL_box x) (tendsto_const_nhds (x:=emb a L Y))
  have he : Continuous (fun f : TraceSpace d => f t) := continuous_eval_const _
  apply tendsto_nhds_unique ((he.tendsto _).comp h)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (a.natAbs+L)] with n hn
  let b := -(n:ℤ)
  let m := 2*n+1
  let j := (a+n).toNat
  let p := padL d b m j L
  have hj : j+L ≤ m := by unfold j m;omega
  have hp (Z : Obs d L) : emb a L Z = emb b m (p Z) := by
    rw [show p = _ from rfl,emb_padL hj,show b + j = a by unfold b j;omega]
  change ⟪emb a L (A*Yᴴ),x⟫_ℂ = pair d (EL (Iv b m) x) (emb a L Y) t
  rw [←emb_toMat,hp Y,pair_emb,observe_apply]
  change _ = ⟪emb a L A,_⟫_ℂ
  rw [hp A,hp (A*Yᴴ),inner_emb_left,inner_emb,inner_emb]
  unfold p
  rw [padL_mul hj,Experiment.pad_adjoint,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.trace_mul_comm (padL _ _ _ _ _ Y * _),Matrix.trace_mul_comm (padL _ _ _ _ _ A)ᴴ]
  simp only [Matrix.mul_assoc]

private lemma local_zero (k : ℕ) (A : Obs d k) (ha : ‖A‖ ≤ 1)
    (hx : ∀ z ∈ HL (Set.Iic 0), ⟪z,x⟫_ℂ = 0) (hy : y ∈ HL (Set.Iic 0)) :
    pair d x y ⟨emb (1-(k:ℤ)) k A,Limited.localMatrix ha⟩ = 0 := by
  let t : Test d := ⟨emb (1-(k:ℤ)) k A,Limited.localMatrix ha⟩
  have h := pair_tendsto (tendsto_const_nhds (x:=x)) (tendsto_EL hy)
  have he : Continuous (fun f : TraceSpace d => f t) := continuous_eval_const _
  apply tendsto_nhds_unique ((he.tendsto _).comp h)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  let B := padL d (1-(n:ℤ)) n (n-k) k A
  have hk : n-k+k ≤ n := by omega
  have hb : ‖B‖ ≤ 1 := (Experiment.norm_padL_le hk _ _).trans ha
  have ht : t = ⟨emb (1-(n:ℤ)) n B,Limited.localMatrix hb⟩ := by
    apply Subtype.ext
    change emb _ _ _ = emb _ _ (padL _ _ _ _ _ _)
    rw [emb_padL hk,show 1-(n:ℤ)+((n-k:ℕ):ℤ) = 1-(k:ℤ) by omega]
  change 0 = pair d x (EL (Iv (1-(n:ℤ)) n) y) t
  rw [ht,←emb_toMat,test_local _ _ _ _ hb,hx _ (HL_mono ((Iv_subset_Iic _ _).trans
    (Set.Iic_subset_Iic.mpr (by omega))) (emb_mem _ _))]

theorem conditional_zero {w : Hs d}
    (hx : ∀ z ∈ HL (Set.Iic 0), ⟪z,x⟫_ℂ = 0) (hy : y ∈ HL (Set.Iic 0))
    (hz : z ∈ HL (Set.Iic 0)) (hw : observe d w = pair d x y) : ⟪z,w⟫_ℂ = 0 := by
  apply tendsto_nhds_unique ((tendsto_EL hz).inner (tendsto_const_nhds (x:=w)))
  refine tendsto_const_nhds.congr fun n => ?_
  let A := cutMat n z
  let c : ℝ := 1+‖A‖
  have hc : 0 < c := by unfold c;positivity
  let B := ((c:ℂ)⁻¹) • A
  have hb : ‖B‖ ≤ 1 := by
    unfold B
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le,
      inv_mul_le_iff₀ hc,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have he := local_zero n B hb hx hy
  rw [←hw,observe_apply] at he
  change ⟪emb (1-(n:ℤ)) n B,w⟫_ℂ = 0 at he
  rw [←emb_toMat]
  change 0 = ⟪emb (1-(n:ℤ)) n A,w⟫_ℂ
  have hA : A = (c:ℂ) • B := (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne') A).symm
  rw [hA,emb_smul,inner_smul_left,he,mul_zero]

end Kpz.ModeExclusion.Quantum
