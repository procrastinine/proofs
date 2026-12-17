import Kpz.ModeExclusion.SiteProducts

/-!
# Restriction of a scalar increment to a finite interval

The restriction of a product with a fresh site first restricts the
past, then takes the ordinary matrix product. The projected past is
exactly the tracial partial sweep.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}


def freshL (q : Matrix (Fin d) (Fin d) ℂ) (x : ℤ) : Hs d →ₗ[ℂ] Hs d where
  toFun := fresh q x
  map_add' v w := by simp only [fresh,map_add,smul_add,sum_add_distrib]
  map_smul' c v := by
    simp only [fresh,map_smul,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

variable {L j : ℕ} (b : ℤ) (hj : j < L)

include hj in
lemma fresh_prefix (q : Matrix (Fin d) (Fin d) ℂ) (P : Matrix (Cfg d j) (Cfg d j) ℂ) :
    fresh q (b+j) (emb b j P) =
      emb b L (padL d 0 L 0 j P * loc ⟨j,hj⟩ q) := by
  have h : 0 + j ≤ L := by omega
  have he (u : Fin j → Lt d) :
      fresh q (b+j) (emb b j (Fv u)) =
        emb b L (padL d 0 L 0 j (Fv u) * loc ⟨j,hj⟩ q) := by
    have hp : padL d 0 L 0 j (Fv u) = tpv (padF L 0 (fun i => fL (u i))) := by
      rw [padL_apply,Fv,toMat_emb_tpv h]
    have hp' : emb b j (Fv u) = emb b L (padL d 0 L 0 j (Fv u)) := by
      rw [←Bond.padL_shift 0 b,zero_add,emb_padL h]
      simp
    have hs := HL_mono (Iv_subset_Iic b j) (emb_mem b (Fv u))
    rw [hp',hp] at hs ⊢
    exact fresh_tensor b ⟨j,hj⟩ _ (by simp [padF]) hs q
  change freshL q _ _ = _
  rw [←Kpz.Setting.complete P,map_sum,Finset.sum_mul,emb_sum,emb_sum,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_smul,emb_smul,map_smul,Matrix.smul_mul,emb_smul]
  exact congrArg _ (he u)

include hj in
lemma project_fresh (q : Matrix (Fin d) (Fin d) ℂ) (hv : v ∈ HL (Set.Iic (b+j-1))) :
    EL (Iv b L) (fresh q (b+j) v) = fresh q (b+j) (EL (Iv b j) v) := by
  have hE := HL_mono (Iv_subset_Iic b j) (EL_mem (Iv b j) v)
  have hsite : b+(j:ℤ) ∈ Iv b L := by simp [Iv,hj]
  refine ext_coef fun u => ?_
  by_cases hu : SuppIn (Iv b L) u
  · rw [EL,cproj_apply_pos _ hu,fresh_apply hv,fresh_apply hE]
    let z := u - Finsupp.single (b+j) (u (b+j))
    by_cases hz : SuppIn (Set.Iic (b+j-1)) z
    · have hs : SuppIn (Iv b j) z := by
        intro k hk
        have hu' : k ∈ Iv b L := by
          by_cases he : k = b+j
          · exact he.symm ▸ hsite
          apply hu
          simpa [z,Finsupp.mem_support_iff,Finsupp.single_eq_of_ne he] using hk
        have hk' := hz hk
        simp only [Set.mem_Iic] at hk'
        exact ⟨hu'.1,by omega⟩
      rw [EL,cproj_apply_pos _ hs]
    · rw [hv z hz,hE z hz]
  · rw [EL,cproj_apply_neg _ hu]
    exact (fresh_mem hE (HL_mono (Iv_subset (by omega) (by omega)) (EL_mem _ _)) hsite q _ hu).symm

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

include hj in
theorem project_pair {G : Gate ι d} {Q : Matrix ι ι ℂ} {z : ℂ} (hc : G.ChargeGate Q q z) :
    EL (Iv b L) (fresh r (b+j) (G.bn Q (b+j-1))) =
      emb b L (padL d 0 L 0 j (G.Tb Q 1) * loc ⟨j,hj⟩ r) := by
  rw [project_fresh b hj _ (G.bn_mem _),←emb_toMat,G.toMat_bn hc le_rfl,sub_self,
    Int.toNat_zero,pow_zero,one_smul,fresh_prefix b hj]

end Kpz.ModeExclusion.Microscopic
