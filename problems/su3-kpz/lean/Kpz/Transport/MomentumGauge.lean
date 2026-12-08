import Kpz.Transport.MomentumAnchor

/-! Finite-volume rightmost-site Fourier conjugation. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting
variable {d : ℕ} [NeZero d]

/-- A Fourier phase attached to the rightmost occupied site of a word. -/
def siteGauge (k : ℝ) : Hs d →L[ℂ] Hs d :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun w => Fibre.ph k (rightSite w) * v w, by
        apply memℓp2 _ (‖v‖^2); intro s
        simpa only [norm_mul,Fibre.norm_ph,one_mul] using sum_le_norm_sq v s⟩
      map_add' := fun u v => ext_coef fun w => by
        change _ * (u w+v w) = _; exact mul_add _ _ _
      map_smul' := fun c v => ext_coef fun w => by
        change _ * (c*v w) = c*(_*v w); ring }
    1 (fun v => by
      rw [one_mul]
      apply norm_le_of_sums _ (norm_nonneg v); intro s
      change ∑ w ∈ s, ‖Fibre.ph k (rightSite w)*v w‖^2 ≤ ‖v‖^2
      simpa only [norm_mul,Fibre.norm_ph,one_mul] using sum_le_norm_sq v s)

lemma siteGauge_apply (k : ℝ) (v : Hs d) (w : Word d) :
    (siteGauge k v) w = Fibre.ph k (rightSite w)*v w := rfl

lemma siteGauge_norm (k : ℝ) (v : Hs d) : ‖siteGauge k v‖ = ‖v‖ := by
  have E : ‖siteGauge k v‖^2 = ‖v‖^2 := by
    rw [norm_sq_eq_tsum,norm_sq_eq_tsum]; simp only [siteGauge_apply,norm_mul,Fibre.norm_ph,one_mul]
  nlinarith [norm_nonneg (siteGauge k v),norm_nonneg v]

lemma phase_neg_k (k : ℝ) (n : ℤ) : Fibre.ph (-k) n = Fibre.ph k (-n) := by
  unfold Fibre.ph; congr 1; push_cast; ring

lemma siteGauge_ew (k : ℝ) (w : Word d) :
    siteGauge k (ew w) = Fibre.ph k (rightSite w) • ew w := by
  apply ext_coef; intro v
  rw [siteGauge_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ew_apply]
  split_ifs with h <;> simp_all

/-- Matrix element in the Hilbert basis of finite words. -/
def wordEntry (A : Hs d →L[ℂ] Hs d) (v w : Word d) : ℂ := (A (ew w)) v

lemma wordEntry_adjoint (A : Hs d →L[ℂ] Hs d) (v w : Word d) :
    wordEntry A.adjoint v w = conj (wordEntry A w v) := by
  unfold wordEntry
  rw [←inner_ew_left,ContinuousLinearMap.adjoint_inner_right,inner_ew_right]

lemma wordEntry_ext {A B : Hs d →L[ℂ] Hs d} (h : ∀ v w, wordEntry A v w = wordEntry B v w) :
    A = B := by
  have ha (w : Word d) : A.adjoint (ew w) = B.adjoint (ew w) := by
    apply ext_coef; intro v
    change wordEntry A.adjoint v w = wordEntry B.adjoint v w
    rw [wordEntry_adjoint,wordEntry_adjoint,h]
  ext1 u; apply ext_coef; intro w
  rw [←inner_ew_left,←ContinuousLinearMap.adjoint_inner_left,ha,
    ContinuousLinearMap.adjoint_inner_left,inner_ew_left]

lemma KΛ_entry_symm (b : ℤ) (L : ℕ) (v w : Word d) :
    conj (wordEntry (KΛ b L) w v) = wordEntry (KΛ b L) v w := by
  unfold wordEntry; rw [←inner_ew_right,(swapBond d).KΛ_symm,inner_ew_left]

private lemma ew_supported {Λ : Set ℤ} {w : Word d} (h : SuppIn Λ w) : ew w ∈ HL Λ := by
  intro v hv; rw [ew_apply,if_neg]; rintro rfl; exact hv h

private lemma KΛ_vacuum (b : ℤ) (L : ℕ) : KΛ b L (ew (0 : Word d)) = 0 := by
  have hv : ew (0 : Word d) ∈ HL ∅ :=
    ew_supported (fun x hx => by simpa using hx)
  rw [(swapBond d).KΛ_apply]; apply Finset.sum_eq_zero; intro X _
  exact (swapBond d).Kb_eq_zero hv b L (notMem_empty _) (notMem_empty _)

private lemma entry_kills_vacuum (b : ℤ) (L : ℕ) (w : Word d) :
    wordEntry (KΛ b L) 0 w = 0 := by
  rw [←KΛ_entry_symm,wordEntry,KΛ_vacuum]; simp

private lemma KΛ_entry_step (b : ℤ) (L : ℕ) (v w : Word d)
    (h : rightSite w + 1 < rightSite v) : wordEntry (KΛ b L) v w = 0 := by
  by_cases hw : w=0
  · subst w; rw [wordEntry,KΛ_vacuum]; rfl
  by_cases hv : v=0
  · subst v; exact entry_kills_vacuum _ _ _
  apply generator_raises b L (rightSite w) (ew_supported (rm_rightSite hw).2) v
  intro hs
  exact (not_le_of_gt h) ((rm_rightSite hv).mem_of_suppIn hs)

lemma KΛ_entry_band (b : ℤ) (L : ℕ) (v w : Word d)
    (h : rightSite w + 1 < rightSite v ∨ rightSite v+1 < rightSite w) :
    wordEntry (KΛ b L) v w = 0 := by
  rcases h with h|h
  · exact KΛ_entry_step _ _ _ _ h
  rw [←KΛ_entry_symm,KΛ_entry_step _ _ _ _ h,map_zero]

lemma raisePart_entry (b : ℤ) (L : ℕ) (v w : Word d) :
    wordEntry (raisePart b L) v w =
      if rightSite v = rightSite w+1 then wordEntry (KΛ b L) v w else 0 := by
  classical
  by_cases hw : w=0
  · subst w
    have h (i : ℤ) : ¬ Rm i (0 : Word d) := fun hi => hi.ne_zero rfl
    simp [wordEntry,raisePart,ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply,
      block_other (h _),KΛ_vacuum]
  have hr := rm_rightSite hw
  let i := rightSite w
  have other (j : ℤ) (hj : j ≠ i) : siteBlock j (ew w) = 0 :=
    block_other (fun h => hj (h.unique hr))
  by_cases hi : i ∈ Finset.Ico b (b+L)
  · unfold wordEntry raisePart
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply]
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [other j hj]; simp),block_own hr]
    by_cases hv : v=0
    · subst v
      rw [siteBlock,cproj_apply_neg _ (fun h => h.ne_zero rfl)]
      have hh := entry_kills_vacuum b L w
      unfold wordEntry at hh; simp [hh]
    by_cases e : rightSite v = rightSite w+1
    · rw [if_pos e]; exact cproj_apply_pos _ (e ▸ rm_rightSite hv)
    · rw [if_neg e]; exact cproj_apply_neg _ (fun h => e (rightSite_of_rm h))
  · have hout : ¬SuppIn (Iv b L) w := fun hs => hi (Finset.mem_Ico.2 (hr.mem_of_suppIn hs))
    have hz : wordEntry (KΛ b L) v w = 0 := by
      rw [←KΛ_entry_symm,wordEntry,(swapBond d).KΛ_mem b L (ew v) w hout,map_zero]
    simp only [hz,ite_self,wordEntry,raisePart,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.mul_apply]
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [other j (fun e => hi (e ▸ hj))]; simp)]
    unfold wordEntry at hz; simp [hz]

/-- Fourier-conjugated bounded operator on the full word Hilbert space. -/
def siteConj (k : ℝ) (A : Hs d →L[ℂ] Hs d) := siteGauge k * A * siteGauge (-k)

lemma siteConj_entry (k : ℝ) (A : Hs d →L[ℂ] Hs d) (v w : Word d) :
    wordEntry (siteConj k A) v w = Fibre.ph k (rightSite v - rightSite w)*wordEntry A v w := by
  simp only [wordEntry,siteConj,ContinuousLinearMap.mul_apply,siteGauge_ew,map_smul,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,siteGauge_apply]
  rw [sub_eq_add_neg,Fibre.ph_add,phase_neg_k]; ring

/-- The only momentum-dependent coefficients raise or lower the anchor by one site. -/
theorem siteConj_generator (b : ℤ) (L : ℕ) (k : ℝ) :
    siteConj k (KΛ (d:=d) b L) - KΛ b L =
      (Fibre.ph k 1-1) • raisePart b L + (Fibre.ph k (-1)-1) • (raisePart b L).adjoint := by
  apply wordEntry_ext; intro v w
  change wordEntry (siteConj k (KΛ b L)) v w - wordEntry (KΛ b L) v w =
    (Fibre.ph k 1-1)*wordEntry (raisePart b L) v w +
    (Fibre.ph k (-1)-1)*wordEntry (raisePart b L).adjoint v w
  rw [siteConj_entry,wordEntry_adjoint,raisePart_entry,raisePart_entry]
  by_cases hi : rightSite v = rightSite w+1
  · rw [if_pos hi,if_neg (by omega),show rightSite v-rightSite w=1 by omega]
    simp; ring
  by_cases hj : rightSite w = rightSite v+1
  · rw [if_neg hi,if_pos hj,KΛ_entry_symm,show rightSite v-rightSite w= -1 by omega]
    simp; ring
  rw [if_neg hi,if_neg hj]; simp only [map_zero,mul_zero,add_zero]
  by_cases h : rightSite v=rightSite w
  · rw [h,sub_self,Fibre.ph_zero,one_mul,sub_self]
  · rw [KΛ_entry_band _ _ _ _ (by omega)]; ring

private lemma phase_gap_norm (k : ℝ) : ‖Fibre.ph k (-1)-1‖ = Dk k := by
  have h : Fibre.ph k (-1) = Complex.exp (-(k:ℂ)*Complex.I) := by
    unfold Fibre.ph; congr 1; push_cast; ring
  rw [h,norm_z_sub_one]

private lemma phase_pos_gap_norm (k : ℝ) : ‖Fibre.ph k 1-1‖ = Dk k := by
  have h : conj (Fibre.ph k 1 - 1) = Fibre.ph k (-1)-1 := by rw [map_sub,conj_ph,map_one]
  rw [← phase_gap_norm k,← h,RCLike.norm_conj]

private lemma phase_pair_norm (k : ℝ) :
    ‖(Fibre.ph k 1-1)+(Fibre.ph k (-1)-1)‖ = Dk k^2 := by
  let z := Fibre.ph k 1
  have he : Fibre.ph k (-1) = conj z := (conj_ph _ _).symm
  have hz : z*conj z = 1 := by rw [Complex.mul_conj',show ‖z‖=1 from Fibre.norm_ph ..]; norm_num
  have ht : (z-1)+(conj z-1) = -((z-1)*conj (z-1)) := by
    rw [map_sub,map_one]; linear_combination hz
  rw [he,ht,norm_neg,norm_mul,RCLike.norm_conj,show ‖z-1‖=Dk k from phase_pos_gap_norm _,sq]

theorem siteConj_generator_norm (b : ℤ) (L : ℕ) (k : ℝ) :
    ‖siteConj k (KΛ (d:=d) b L) - KΛ b L‖ ≤ 4*Dk k := by
  rw [siteConj_generator]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,phase_pos_gap_norm,phase_gap_norm,ContinuousLinearMap.adjoint.norm_map]
  nlinarith [mul_le_mul_of_nonneg_left (raisePart_norm (d:=d) b L) (Dk_nonneg k)]

theorem siteConj_generator_pair (b : ℤ) (L : ℕ) (k : ℝ) :
    ‖(siteConj k (KΛ (d:=d) b L) - KΛ b L)+(siteConj (-k) (KΛ b L)-KΛ b L)‖ ≤ 4*Dk k^2 := by
  rw [siteConj_generator,siteConj_generator,phase_neg_k,phase_neg_k,neg_neg]
  set z := Fibre.ph k 1 -1
  set y := Fibre.ph k (-1)-1
  let R := raisePart (d:=d) b L
  change ‖(z • R+y • R.adjoint)+(y • R+z • R.adjoint)‖ ≤ _
  rw [add_add_add_comm,← add_smul z y R,← add_smul y z R.adjoint,add_comm y z]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,show ‖z+y‖=Dk k^2 from phase_pair_norm _,ContinuousLinearMap.adjoint.norm_map]
  nlinarith [mul_le_mul_of_nonneg_left (raisePart_norm (d:=d) b L) (sq_nonneg (Dk k))]

end Kpz.Transport

