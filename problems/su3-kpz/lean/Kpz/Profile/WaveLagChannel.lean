import Kpz.Profile.WaveLag

/-!
# Predicting a transported charge one site at a time

Testing a translated cut against a vector supported to its left removes
one physical site. On the auxiliary matrix this operation is the ordinary
one-site channel. Averaging the translation with the identity gives the
corresponding average of the channel and the identity.
-/

noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]

variable {G : Gate α d} {Q : Matrix α α ℂ} {x : Hs d}


lemma bn_add (G : Gate α d) (Q P : Matrix α α ℂ) (m : ℤ) :
    G.bn (Q+P) m = G.bn Q m + G.bn P m := by
  apply ext_coef
  intro w
  rw [lp.coeFn_add,Pi.add_apply,bn_apply,bn_apply,bn_apply]
  by_cases hw : SuppIn (Set.Iic m) w
  · simp only [bnc,ite_eq_left hw,bnk,G.chn_add,tauG_add]
  · simp [bnc,hw]

lemma bn_smul (G : Gate α d) (Q : Matrix α α ℂ) (c : ℂ) (m : ℤ) :
    G.bn (c • Q) m = c • G.bn Q m := by
  apply ext_coef
  intro w
  rw [lp.coeFn_smul,Pi.smul_apply,bn_apply,bn_apply,smul_eq_mul]
  by_cases hw : SuppIn (Set.Iic m) w
  · simp only [bnc,ite_eq_left hw,bnk,G.chn_smul,tauG_smul]
  · simp [bnc,hw]

lemma cutMat_bn_any (G : Gate α d) (Q : Matrix α α ℂ) (r : ℕ) :
    cutMat r (G.bn Q 0) = ptrA (G.Ugᴴ * auxHom α (Cfg d r) Q * G.Ug) := by
  have h : cutMat r (G.bn Q 0) = G.Tb (r := r) Q 1 := by
    apply ext_cf
    intro v
    have hv := wd_supp (1-(r:ℤ)) v
    have hw : SuppIn (Set.Iic 0) (wd (1-r) v) := hv.mono fun x hx => by
      simp only [Iv,Set.mem_ofPred_eq,Set.mem_Iic] at hx ⊢
      omega
    have h' : SuppIn (Set.Ici (0+1-(r:ℤ))) (wd (1-r) v) := hv.mono fun x hx => by
      simp only [Iv,Set.mem_ofPred_eq,Set.mem_Ici] at hx ⊢
      omega
    rw [cutMat,cf_toMat,bn_apply,G.bnc_eq hw h',G.bnk_eq_cf hv (by omega),rst_wd]
  rw [h,Tb,map_one,Matrix.mul_one]

lemma shift_left_mem (hx : x ∈ HL (Set.Iic 0)) : Sh (-1) x ∈ HL (Set.Iic 0) := by
  intro w hw
  rw [Sh_apply]
  refine hx _ fun hs => hw ?_
  rw [SuppIn,support_shW] at hs
  intro k hk
  have h := hs (Set.mem_image_of_mem _ hk)
  simp only [Set.mem_Iic] at h ⊢
  omega

lemma inner_shift_bn (G : Gate α d) (Q : Matrix α α ℂ) (hx : x ∈ HL (Set.Iic 0)) :
    ⟪Sh (-1) x,G.bn Q 0⟫_ℂ = ⟪x,G.bn (G.Phi Q 1 1) 0⟫_ℂ := by
  rw [← inner_Sh 1 x,← bn_translate]
  apply sub_eq_zero.mp
  rw [← inner_sub_right]
  refine inner_eq_zero_of _ _ fun w => ?_
  by_cases hw : SuppIn (Set.Iic 0) w
  · right
    let r := Kpz.Setting.bd w + 1
    have hr : SuppIn (Set.Ici (0 + 1 - (r:ℤ))) w := by
      intro k hk
      have h := natAbs_le_bd (Finset.mem_coe.mp hk)
      simp only [Set.mem_Ici,r]
      omega
    have hr' : SuppIn (Set.Ici (1 + 1 - ((r+1:ℕ):ℤ))) w := by
      convert hr using 2
      omega
    have hw' : SuppIn (Set.Iic 1) w := hw.mono (Set.Iic_subset_Iic.mpr zero_le_one)
    have he : lout w 1 = 1 := by
      apply lout_of_eq_zero
      by_contra h
      have := hw (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr h))
      simp at this
    rw [lp.coeFn_sub,Pi.sub_apply,bn_apply,bn_apply,G.bnc_eq hw' hr',G.bnc_eq hw hr,
      bnk,bnk,show (1:ℤ)+1-((r+1:ℕ):ℤ) = 0+1-r by omega,chn,
      show (0:ℤ)+1-r+r = 1 by omega,he,sub_self]
  · exact Or.inl (hx w hw)

def averageChannel (G : Gate α d) (Q : Matrix α α ℂ) :=
  (1/2:ℂ) • (Q + G.Phi Q 1 1)

lemma inner_average_bn (G : Gate α d) (Q : Matrix α α ℂ) (hx : x ∈ HL (Set.Iic 0)) :
    ⟪averageShift x,G.bn Q 0⟫_ℂ = ⟪x,G.bn (averageChannel G Q) 0⟫_ℂ := by
  rw [averageShift,averageChannel,bn_smul,bn_add,inner_smul_right,inner_add_right,
    inner_smul_left,inner_add_left,inner_shift_bn G Q hx]
  rw [map_div₀,map_one,show conj (2:ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]

lemma averaged_left_mem (hx : x ∈ HL (Set.Iic 0)) (l : ℕ) :
    averaged x l ∈ HL (Set.Iic 0) := by
  induction l with
  | zero => exact hx
  | succ l ih => exact Submodule.smul_mem _ _ (Submodule.add_mem _ ih (shift_left_mem ih))

theorem inner_averaged_bn (G : Gate α d) (Q : Matrix α α ℂ)
    (hx : x ∈ HL (Set.Iic 0)) (l : ℕ) :
    ⟪averaged x l,G.bn Q 0⟫_ℂ = ⟪x,G.bn ((averageChannel G)^[l] Q) 0⟫_ℂ := by
  induction l generalizing Q with
  | zero => rfl
  | succ l ih =>
    rw [averaged,inner_average_bn G Q (averaged_left_mem hx l),ih,
      Function.iterate_succ_apply]

theorem inner_shift_power {q : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ}
    (h : G.ChargeGate Q q lam) (hx : x ∈ HL (Set.Iic 0)) (m : ℕ) :
    ⟪Sh (-(m:ℤ)) x,G.bn Q 0⟫_ℂ = lam ^ m * ⟪x,G.bn Q 0⟫_ℂ := by
  induction m generalizing x with
  | zero => simp [Sh_zero]
  | succ m ih =>
    rw [Nat.cast_succ,neg_add,← Sh_add,ih (shift_left_mem hx),inner_shift_bn G Q hx,
      G.Phi_Q h,bn_smul,inner_smul_right,pow_succ,mul_assoc]

theorem norm_moment_le (G : Gate α d) (H : Gate β d) (Q : Matrix α α ℂ)
    (P : Matrix β β ℂ) (l : ℕ) :
    let z := G.bn Q 0 - H.bn P 0
    ‖⟪z,averaged z l⟫_ℂ‖ ≤ ‖z‖ *
      ‖G.bn ((averageChannel G)^[l] Q) 0 - H.bn ((averageChannel H)^[l] P) 0‖ := by
  intro z
  have hz : z ∈ HL (Set.Iic 0) := Submodule.sub_mem _ (G.bn_mem (Q := Q) 0) (H.bn_mem (Q := P) 0)
  rw [← inner_conj_symm,Complex.norm_conj]
  have he : ⟪averaged z l,z⟫_ℂ =
      ⟪z,G.bn ((averageChannel G)^[l] Q) 0 - H.bn ((averageChannel H)^[l] P) 0⟫_ℂ := by
    conv_lhs => rhs; unfold z
    rw [inner_sub_right,inner_averaged_bn G Q hz,inner_averaged_bn H P hz,inner_sub_right]
  rw [he]
  exact norm_inner_le_norm _ _

end Kpz.Profile.Cut
