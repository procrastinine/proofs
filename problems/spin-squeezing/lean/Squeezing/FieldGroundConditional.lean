module

public import Squeezing.FieldGroundAligned

@[expose] public section

/-!
# Charge-conserving exchange conditioned on a third spin

Each positive term has the form P n P where P is the difference
between the identity and a swap and n is the occupation of a third
site. Any nonnegative sum annihilates all symmetric spin states.
On a single flipped spin all such terms vanish, but after applying
the total X spin a positive term can detect the position of the flip.
This gives a microscopic test for lack of rotational invariance.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture HybridQuench
open scoped InnerProductSpace

variable {N : ℕ}

def bondDefect (i j : Fin N) : Op N :=
  1 - permutation (Equiv.swap i j)

def occupied (k : Fin N) : Op N :=
  diagonal (fun x => if x k then 1 else 0)

def conditional (i j k : Fin N) : Op N :=
  bondDefect i j * (occupied k * bondDefect i j)

theorem bondDefect_rotational (i j : Fin N) : Rotational (bondDefect i j) := by
  have ht := Rotational.exchange (fun _ : Unit => i) (fun _ => j) (fun _ => 1)
  simpa only [exchange,Fintype.sum_unique,Complex.ofReal_one,one_smul,bondDefect] using! ht

theorem occupied_projection (k : Fin N) (v : Space N) :
    occupied k (occupied k v) = occupied k v := by
  apply PiLp.ext
  intro x
  cases h : x k <;> simp [occupied,h]

theorem occupied_symmetric (k : Fin N) : (occupied k).toLinearMap.IsSymmetric := by
  exact diagonal_symmetric _ (by intro x; split <;> simp)

theorem occupied_charge (k : Fin N) : Commute (occupied k) (jz N) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  exact mul_left_comm ..

theorem conditional_charge (i j k : Fin N) : Commute (conditional i j k) (jz N) :=
  (bondDefect_rotational i j).z.mul_left
    ((occupied_charge k).mul_left (bondDefect_rotational i j).z)

theorem conditional_form (i j k : Fin N) (v w : Space N) :
    inner ℂ v (conditional i j k w) =
      inner ℂ (occupied k (bondDefect i j v)) (occupied k (bondDefect i j w)) := by
  have hP (u z : Space N) : inner ℂ (bondDefect i j u) z = inner ℂ u (bondDefect i j z) :=
    (bondDefect_rotational i j).symmetric _ _
  have hn (u z : Space N) : inner ℂ (occupied k u) z = inner ℂ u (occupied k z) :=
    occupied_symmetric k _ _
  change inner ℂ v (bondDefect i j (occupied k (bondDefect i j w))) = _
  rw [hn,occupied_projection,hP]

theorem conditional_symmetric (i j k : Fin N) :
    (conditional i j k).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℂ (conditional i j k v) w = inner ℂ v (conditional i j k w)
  rw [←inner_conj_symm,conditional_form,conditional_form,inner_conj_symm]

theorem conditional_energy (i j k : Fin N) (v : Space N) :
    expval (conditional i j k) v = ‖occupied k (bondDefect i j v)‖^2 := by
  rw [expval,conditional_form,norm_square]

theorem conditional_aligned (i j k : Fin N) : conditional i j k (plusX N) = 0 := by
  have h : bondDefect i j (plusX N) = 0 := by
    change plusX N - permute (Equiv.swap i j) (plusX N) = 0
    rw [sub_eq_zero]
    exact PiLp.ext fun _ => rfl
  change bondDefect i j (occupied k (bondDefect i j (plusX N))) = 0
  rw [h,map_zero,map_zero]

variable {Edge : Type*} [Fintype Edge] (l r s : Edge → Fin N) (J : Edge → ℝ)

def conditionedSum : Op N := ∑ i, (J i:ℂ) • conditional (l i) (r i) (s i)

theorem conditionedSum_charge : Commute (conditionedSum l r s J) (jz N) := by
  unfold conditionedSum
  apply Commute.sum_left
  intro i _
  exact commute_scalar (conditional_charge _ _ _) _

theorem conditionedSum_symmetric : (conditionedSum l r s J).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℂ (conditionedSum l r s J u) v = inner ℂ u (conditionedSum l r s J v)
  simp only [conditionedSum,sum_apply,smul_apply,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ((J i:ℂ)*·) (conditional_symmetric (l i) (r i) (s i) u v)

theorem conditionedSum_energy (v : Space N) :
    expval (conditionedSum l r s J) v =
      ∑ i, J i * ‖occupied (s i) (bondDefect (l i) (r i) v)‖^2 := by
  simp only [conditionedSum,expval,sum_apply,smul_apply,inner_sum,inner_smul_right,
    Complex.re_sum,Complex.re_ofReal_mul,conditional_form,norm_square]

theorem conditionedSum_ground (hJ : ∀ i, 0 ≤ J i) :
    Ground (conditionedSum l r s J) 0 (plusX N) := by
  refine ⟨conditionedSum_symmetric l r s J,plusX_norm N,?_,?_⟩
  · simp only [conditionedSum,sum_apply,smul_apply,conditional_aligned,smul_zero,
      Finset.sum_const_zero,Complex.ofReal_zero,zero_smul]
  · intro v
    rw [conditionedSum_energy,zero_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hJ _) (sq_nonneg _)

/-- A one-particle vector in the computational basis. -/
def singleUp (i : Fin N) : Config N := fun u => decide (u=i)

def magnon (i : Fin N) : Space N :=
  WithLp.toLp 2 fun x => if x = singleUp i then 1 else 0

theorem magnon_value (i : Fin N) (x : Config N) :
    magnon i x = if x = singleUp i then 1 else 0 := rfl

theorem occupied_defect (i j k : Fin N) (v : Space N) (x : Config N) :
    occupied k (bondDefect i j v) x =
      (if x k then (1:ℂ) else 0) * (v x - v (fun t => x (Equiv.swap i j t))) := rfl

theorem conditional_magnon (i j k : Fin N) (hi : k ≠ i) (hj : k ≠ j)
    (u : Fin N) : conditional i j k (magnon u) = 0 := by
  have ht : occupied k (bondDefect i j (magnon u)) = 0 := by
    apply PiLp.ext
    intro x
    rw [occupied_defect,magnon_value,magnon_value]
    by_cases hx : x k = true
    · have he : (fun t => x (Equiv.swap i j t)) = singleUp u ↔ x = singleUp u := by
        by_cases hu : u=k
        · subst u
          have hp (t : Fin N) : singleUp k (Equiv.swap i j t) = singleUp k t := by
            have hh : Equiv.swap i j t = k ↔ t = k := by
              conv_lhs => rhs; rw [←Equiv.swap_apply_of_ne_of_ne hi hj]
              exact (Equiv.swap i j).injective.eq_iff
            simp [singleUp,hh]
          constructor
          · intro hh
            funext t
            have ht := congrFun hh (Equiv.swap i j t)
            simpa only [Equiv.swap_apply_self,hp] using ht
          · intro hh
            rw [hh]
            exact funext hp
        · have h₁ : x ≠ singleUp u := by
            intro h
            have h' := congrFun h k
            simp [hx,singleUp,Ne.symm hu] at h'
          have h₂ : (fun t => x (Equiv.swap i j t)) ≠ singleUp u := by
            intro h
            have h' := congrFun h k
            simp [Equiv.swap_apply_of_ne_of_ne hi hj,hx,singleUp,Ne.symm hu] at h'
          exact iff_of_false h₂ h₁
      simp [he]
    · simp [hx]
  change bondDefect i j (occupied k (bondDefect i j (magnon u))) = _
  rw [ht,map_zero]

theorem conditionedSum_magnon (hi : ∀ e, s e ≠ l e) (hj : ∀ e, s e ≠ r e)
    (u : Fin N) : conditionedSum l r s J (magnon u) = 0 := by
  simp only [conditionedSum,sum_apply,smul_apply]
  apply Finset.sum_eq_zero
  intro e _
  rw [conditional_magnon _ _ _ (hi e) (hj e),smul_zero]

/-- In a configuration with site k occupied, the only flip that can
reach a single particle at i ≠ k is the flip at k. -/
theorem magnon_x (i k : Fin N) (hi : k ≠ i)
    (x : Config N) (hx : x k = true) :
    jx N (magnon i) x = (1/2:ℂ) * magnon i (ChainOperators.flip k x) := by
  have hc (f : Fin N → Space N) : (∑ i, f i) x = ∑ i, f i x :=
    map_sum (PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Config N => ℂ) x) f Finset.univ
  rw [jx,sum_apply,hc]
  rw [Finset.sum_eq_single k]
  · rfl
  · intro j _ hj
    have he : ChainOperators.flip j x ≠ singleUp i := by
      intro h
      have hh := congrFun h k
      simp [ChainOperators.flip,Ne.symm hj,hx,singleUp,hi] at hh
    change (1/2:ℂ) * magnon i (ChainOperators.flip j x) = _
    rw [magnon_value,ite_eq_right he,mul_zero]
  · simp

theorem magnon_detect (i j k : Fin N) (hd : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) :
    occupied k (bondDefect i j (jx N (magnon i))) ≠ 0 := by
  let x := ChainOperators.flip k (singleUp i)
  have hx : x k = true := by simp [x,ChainOperators.flip,singleUp,hi]
  have hx' : ChainOperators.flip k x = singleUp i := by
    exact (ChainOperators.flip k).left_inv (singleUp i)
  let y := fun t => x (Equiv.swap i j t)
  have hy : y k = true := by simp [y,Equiv.swap_apply_of_ne_of_ne hi hj,hx]
  have hy' : ChainOperators.flip k y ≠ singleUp i := by
    intro h
    have ht := congrFun h i
    simp [ChainOperators.flip,y,x,singleUp,Ne.symm hd,Ne.symm hi,Ne.symm hj] at ht
  intro h
  have ht := congrArg (fun v : Space N => v x) h
  rw [occupied_defect,magnon_x i k hi x hx,magnon_x i k hi y hy,
    magnon_value,magnon_value,ite_eq_left hx',ite_eq_right hy',ite_eq_left hx] at ht
  norm_num at ht

theorem conditionedSum_not_rotational (hi : ∀ e, s e ≠ l e) (hj : ∀ e, s e ≠ r e)
    (hJ : ∀ e, 0 ≤ J e) (hactive : ∃ e, 0 < J e ∧ l e ≠ r e) :
    ¬ Commute (conditionedSum l r s J) (jx N) := by
  obtain ⟨e,he,hd⟩ := hactive
  let v := jx N (magnon (l e))
  have hp : 0 < expval (conditionedSum l r s J) v := by
    rw [conditionedSum_energy]
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hJ i) (sq_nonneg _))
    refine ⟨e,Finset.mem_univ _,mul_pos he ?_⟩
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (magnon_detect _ _ _ hd (hi e) (hj e)))
  intro hc
  have ht : conditionedSum l r s J v = jx N (conditionedSum l r s J (magnon (l e))) :=
    congrArg (fun A : Op N => A (magnon (l e))) hc.eq
  rw [conditionedSum_magnon l r s J hi hj,map_zero] at ht
  rw [expval,ht,inner_zero_right,Complex.zero_re] at hp
  exact (lt_irrefl _ hp)

end Squeezing.FieldGround
