import Kpz.Profile.WaveTodaCommon

/-!
# The first diagonal entry of each flag spectral projection

A polynomial in the height matrix must have degree at least `d-2`
for the first and last heights to interact. At degree `d-2` a unique
nearest-neighbour path joins them. Lagrange interpolation therefore
evaluates the opposite corner of each spectral projection. Reflection
and the rank-one identity give its first diagonal entry.
-/

noncomputable section

open Matrix Finset Kpz.Profile.Cut.Jet Kpz.Profile.Scatter.Cell

namespace Kpz.Profile.Toda

variable {d : ℕ}

def interpolant (s : Finset (Plane d)) : Matrix (Plane d) (Plane d) ℝ :=
  ∑ k : Plane d, (∏ j ∈ s, (eigen k.val - eigen j.val)) • projection k

def gaps (k : Plane d) : ℝ :=
  ∏ j ∈ univ.erase k, (eigen k.val - eigen j.val)

theorem gaps_ne_zero (k : Plane d) : gaps k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  exact sub_ne_zero.mpr fun e => (mem_erase.mp hj).1 (Fin.ext (eigen_strict.injective e.symm))

@[simp] theorem interpolant_empty (d : ℕ) :
    interpolant (∅ : Finset (Plane d)) = 1 := by
  simp [interpolant,projection_sum]

theorem interpolant_insert {s : Finset (Plane d)} {i : Plane d} (hi : i ∉ s) :
    interpolant (insert i s) =
      (generator d - eigen i.val • (1 : Matrix _ _ _)) * interpolant s := by
  rw [interpolant,interpolant,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_insert hi,mul_smul,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.one_mul,generator_projection,← sub_smul,smul_comm]

theorem interpolant_erase (k : Plane d) :
    interpolant (univ.erase k) = gaps k • projection k := by
  rw [interpolant,Finset.sum_eq_single k]
  · rfl
  · intro j _ hj
    rw [Finset.prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) (sub_self _),zero_smul]
  · simp

lemma weight_rev (i : Plane d) : weight i.rev = weight i := by
  have hh : (height i.rev : ℝ) = d-(height i:ℝ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show height i.rev + height i = d by unfold height; rw [Fin.val_rev]; omega)
  rw [weight,weight,hh,sub_sub_cancel,mul_comm]

lemma cartan_rev (i j : Plane d) : cartan d i.rev j.rev = cartan d i j := by
  have ha : (i.rev.val+1=j.rev.val ∨ j.rev.val+1=i.rev.val) ↔
      (i.val+1=j.val ∨ j.val+1=i.val) := by
    rw [Fin.val_rev,Fin.val_rev]
    omega
  simp only [cartan,Matrix.map_apply,CartanMatrix.A,Matrix.of_apply,ha,Fin.rev_inj]

lemma generator_rev (i j : Plane d) : generator d i.rev j.rev = generator d i j := by
  simp only [generator,Matrix.diagonal_mul,weight_rev,cartan_rev]

lemma interpolant_rev (s : Finset (Plane d)) (i j : Plane d) :
    interpolant s i.rev j.rev = interpolant s i j := by
  induction s using Finset.induction_on generalizing i j with
  | empty => simp [Matrix.one_apply]
  | @insert a s ha ih =>
    rw [interpolant_insert ha,Matrix.mul_apply,Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    simp only [Fin.revPerm_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,generator_rev,ih,Fin.rev_inj]

theorem projection_rev (k i j : Plane d) :
    projection k i.rev j.rev = projection k i j := by
  have he := interpolant_rev (univ.erase k) i j
  rw [interpolant_erase,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at he
  exact mul_left_cancel₀ (gaps_ne_zero k) he

theorem projection_diagonal_nonneg (k i : Plane d) : 0 ≤ projection k i i := by
  change 0 ≤ vector k i * ((mass k)⁻¹ * wave k i)
  rw [vector_eq,show weight i * wave k i * ((mass k)⁻¹ * wave k i) =
    weight i * (mass k)⁻¹ * (wave k i)^2 by ring]
  exact mul_nonneg (mul_nonneg (weight_pos i).le (inv_nonneg.mpr (mass_pos k).le)) (sq_nonneg _)

theorem projection_abs_rev (k i : Plane d) : |projection k i.rev i| = projection k i i := by
  refine (sq_eq_sq₀ (abs_nonneg _) (projection_diagonal_nonneg k i)).mp ?_
  rw [sq_abs,pow_two,pow_two]
  have hr := projection_rev k i i.rev
  rw [Fin.rev_rev] at hr
  conv_lhs => rhs; rw [hr]
  conv_rhs => lhs; rw [← projection_rev k i i]
  simp only [projection,vecMulVec_apply]
  ring

lemma generator_lower {i j : Plane d} (h : j.val + 1 = i.val) :
    generator d i j = -weight i := by
  have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  simp [generator,Matrix.diagonal_mul,cartan,CartanMatrix.A,h,hne]

lemma generator_below {i j : Plane d} (h : j.val + 1 < i.val) :
    generator d i j = 0 := by
  have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  have hn : ¬(i.val+1=j.val ∨ j.val+1=i.val) := by omega
  simp [generator,Matrix.diagonal_mul,cartan,CartanMatrix.A,hn,hne]

variable [NeZero (d-1)]

/-- Below the last reachable height, the interpolating polynomial vanishes.
At that height only a product of lower-diagonal entries contributes. -/
theorem interpolant_path (s : Finset (Plane d)) (i : Plane d) (h : s.card ≤ i.val) :
    interpolant s i 0 =
      if s.card = i.val then ∏ n ∈ range s.card, -(((n:ℝ)+2)*(d-((n:ℝ)+2))) else 0 := by
  induction s using Finset.induction_on generalizing i with
  | empty =>
    have hh : 0 = i.val ↔ i = 0 := by rw [← Fin.val_inj]; simp [eq_comm]
    simp [Matrix.one_apply,hh]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h ⊢
    rw [interpolant_insert ha,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.sub_apply,Matrix.smul_apply,ih i (by omega),ite_eq_right (by omega),smul_zero,sub_zero,
      Matrix.mul_apply]
    let p : Plane d := ⟨i.val - 1, by omega⟩
    have hp : p.val + 1 = i.val := by unfold p; simp only; omega
    rw [Finset.sum_eq_single p]
    · rw [generator_lower hp,ih p (by omega)]
      by_cases he : s.card + 1 = i.val
      · rw [ite_eq_left he,ite_eq_left (by omega),Finset.prod_range_succ]
        have hi : (height i:ℝ) = (s.card:ℝ)+2 := by
          exact_mod_cast (show height i = s.card+2 by unfold height; omega)
        rw [weight,hi,mul_comm]
      · rw [ite_eq_right he,ite_eq_right (by omega),mul_zero]
    · intro j _ hj
      have hj' : j.val ≠ p.val := fun e => hj (Fin.ext e)
      by_cases hij : j.val + 1 < i.val
      · rw [generator_below hij,zero_mul]
      · rw [ih j (by omega),ite_eq_right (by omega),mul_zero]
    · simp

theorem projection_first_product (k : Plane d) :
    |gaps k| * projection k 0 0 =
      ∏ n ∈ range (d-2), ((n:ℝ)+2)*(d-((n:ℝ)+2)) := by
  have hk : (univ.erase k).card = d-2 := by
    simp [Finset.card_erase_of_mem,Nat.sub_sub]
  have hr : (0 : Plane d).rev.val = d-2 := by simp [Fin.val_rev,Nat.sub_sub]
  have he := interpolant_path (univ.erase k) (Fin.rev 0) (by omega)
  rw [hk,hr,ite_eq_left rfl,interpolant_erase,Matrix.smul_apply,smul_eq_mul] at he
  rw [← projection_abs_rev k 0,← abs_mul,he,Finset.abs_prod]
  refine Finset.prod_congr rfl fun n hn => ?_
  have hn' : (n:ℝ)+2 ≤ d := by
    exact_mod_cast (show n+2 ≤ d by rw [mem_range] at hn; omega)
  rw [abs_neg,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hn'))]

end Kpz.Profile.Toda
