import Kpz.ModeExclusion.Pairing
import Kpz.Setting.OpenChain

/-! # The two-letter probe is the embedded matrix product -/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}


lemma one_coeff (r : Matrix (Fin d) (Fin d) ℂ) (y : ℤ) (a : Lt d) :
    qv r y (Finsupp.single y a) = cL a r := by
  have he : Finsupp.single y a = wd y (fun _ : Fin 1 => a) := by
    refine Finsupp.ext fun j => ?_
    by_cases hj : j = y
    · subst j
      simp [wd_apply,wfun]
    rw [Finsupp.single_eq_of_ne hj,wd_apply_out _ _ (by omega)]
  rw [he,qv,emb_apply_wd,cf_loc,ite_eq_left (by intro i hi;exact (hi (Subsingleton.elim i 0)).elim)]
  rfl

lemma fresh_apply (hv : v ∈ HL (Set.Iic (y-1))) (q : Matrix (Fin d) (Fin d) ℂ) (u : Word d) :
    fresh q y v u = cL (u y) q * v (u - Finsupp.single y (u y)) := by
  rw [fresh,←inner_ew_left,inner_sum,sum_eq_single (u y)]
  · rw [inner_smul_right,inner_ew_left,one_coeff];rfl
  · intro b _ hb
    rw [inner_smul_right,inner_ew_left]
    have he : writeLetter y b v u = 0 := by
      change v (u - Finsupp.single y b) = 0
      refine hv _ fun h => ?_
      have h' := apply_eq_zero_of_suppIn h (x := y) (by simp)
      exact hb (by simpa [sub_eq_zero] using (congrArg Neg.neg h'))
    rw [he,mul_zero]
  · simp

lemma wd_erase {m : ℕ} (u : Fin m → Lt d) (b : ℤ) (i : Fin m) :
    wd b u - Finsupp.single (b+i) (u i) = wd b (Function.update u i 0) := by
  refine Finsupp.ext fun z => ?_
  by_cases hz : b ≤ z ∧ z < b + m
  · obtain ⟨j,hj⟩ : ∃ j : Fin m, z = b + j := ⟨⟨(z-b).toNat,by omega⟩,by simp;omega⟩
    subst z
    rw [Finsupp.sub_apply,wd_apply_add,wd_apply_add]
    by_cases h : j = i
    · simp [h]
    rw [Function.update_of_ne h,Finsupp.single_eq_of_ne (by omega),sub_zero]
  · rw [Finsupp.sub_apply,wd_apply_out _ _ hz,wd_apply_out _ _ hz,
      Finsupp.single_eq_of_ne (by omega),sub_zero]

lemma fresh_mem {b : ℤ} {m : ℕ} (hv : v ∈ HL (Set.Iic (y-1))) (hi : v ∈ HL (Iv b m))
    (hy : y ∈ Iv b m) (q : Matrix (Fin d) (Fin d) ℂ) : fresh q y v ∈ HL (Iv b m) := by
  intro u hu
  rw [fresh_apply hv,hi, mul_zero]
  intro h
  refine hu fun j hj => ?_
  by_cases he : j = y
  · exact he.symm ▸ hy
  apply h
  rw [mem_coe,Finsupp.mem_support_iff,Finsupp.sub_apply,Finsupp.single_eq_of_ne he,sub_zero]
  exact Finsupp.mem_support_iff.mp (mem_coe.mp hj)

lemma fresh_tensor {m : ℕ} (b : ℤ) (j : Fin m)
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (ha : A j = 1)
    (hp : emb b m (tpv A) ∈ HL (Set.Iic (b+j-1))) (q : Matrix (Fin d) (Fin d) ℂ) :
    fresh q (b+j) (emb b m (tpv A)) = emb b m (tpv A * loc j q) := by
  have hm := fresh_mem hp (emb_mem b (tpv A)) (by simp [Iv]) q
  conv_lhs => rw [←emb_eq_of_mem hm]
  refine congrArg (emb b m) (ext_cf fun t => ?_)
  rw [cf_toMat,fresh_apply hp,wd_apply_add,wd_erase,emb_apply_wd,cf_tpv,
    ←tpv_update_one,tpv_mul,cf_tpv]
  rw [←mul_prod_erase univ _ (mem_univ j)]
  conv_rhs => rw [←mul_prod_erase univ _ (mem_univ j)]
  rw [Function.update_self,Function.update_self,ha,Matrix.one_mul,cL_one,ite_eq_left rfl,one_mul]
  refine congrArg _ (prod_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (ne_of_mem_erase hi),Function.update_of_ne (ne_of_mem_erase hi),
    Matrix.mul_one]

lemma fresh_product {m : ℕ} (b : ℤ) {i j : Fin m} (h : i < j)
    (q r : Matrix (Fin d) (Fin d) ℂ) :
    fresh r (b+j) (qv q (b+i)) = emb b m (loc i q * loc j r) := by
  have hp := spin_past q (show b+i < b+j by omega)
  rw [←emb_loc b i q,←tpv_update_one] at hp ⊢
  exact fresh_tensor b j _ (Function.update_of_ne h.ne' _ _) hp r

end Kpz.ModeExclusion.Microscopic
