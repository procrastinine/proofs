module

public import Squeezing.MixedDephasing

@[expose] public section

/-!
# Exchange evolution preserves the mixed product

Every word of a given total $X$ eigenvalue has the same probability
in the product ensemble. Any operator commuting with $X$ therefore
commutes with its density, including the propagator of a spin exchange
Hamiltonian. This argument includes pure polarization without taking
a logarithm of the density.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange ThermalQuench HybridProduct ThermalTail
open scoped InnerProductSpace

variable {N : ℕ} {A U : Op N}

def up (b : Config N) := (Finset.univ.filter fun i => b i = true).card

theorem level_count (b : Config N) : level b = up b - (N:ℝ)/2 := by
  have h := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => b i = true)
  rw [Finset.card_univ,Fintype.card_fin] at h
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) h
  rw [Nat.cast_add] at he
  unfold level sgn up
  rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [he]

theorem law_count (p : ℝ) (b : Config N) :
    law p b = ((1+p)/2)^up b * ((1-p)/2)^(N-up b) := by
  have he (s : Bool) : bias p s = if s=true then (1+p)/2 else (1-p)/2 := by
    cases s <;> simp [bias,sgn,sub_eq_add_neg]
  have hc := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => b i = true)
  rw [Finset.card_univ,Fintype.card_fin] at hc
  unfold law up
  simp_rw [he]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  congr 2
  omega

theorem law_level (p : ℝ) {b c : Config N} (h : level b = level c) :
    law p b = law p c := by
  rw [level_count,level_count] at h
  have he : up b = up c := by
    exact_mod_cast (show (up b:ℝ) = up c by linarith only [h])
  rw [law_count,law_count,he]

theorem state_ket (p : ℝ) (b : Config N) :
    state N p 0 (ket b) = (law p b:ℂ) • ket b := by
  simp only [state,mixture,sum_apply,smul_apply,twisted_initial,projector_apply,ket_inner]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

theorem off_level (hX : Commute U (jx N)) (b c : Config N) (hne : level b ≠ level c) :
    ⟪ket b,U (ket c)⟫_ℂ = 0 := by
  have he : (level b:ℂ)*⟪ket b,U (ket c)⟫_ℂ =
      (level c:ℂ)*⟪ket b,U (ket c)⟫_ℂ := by
    have hc : jx N (U (ket c)) = U (jx N (ket c)) :=
      DFunLike.congr_fun hX.symm.eq (ket c)
    have hf := jx_symmetric (ket b) (U (ket c))
    rw [hc,jx_eigen,jx_eigen,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hf
    exact hf
  exact (mul_eq_zero.mp (show ((level b:ℂ)-level c)*⟪ket b,U (ket c)⟫_ℂ = 0 by
    rw [sub_mul,he,sub_self])).resolve_left
      (sub_ne_zero.mpr (fun hh => hne (Complex.ofReal_injective hh)))

theorem commutes_product (hX : Commute U (jx N)) (p : ℝ) :
    Commute U (state N p 0) := by
  obtain ⟨b,hb⟩ := ket_basis N
  apply basis_ext b
  intro i j
  rw [hb,hb]
  change ⟪ket i,U (state N p 0 (ket j))⟫_ℂ = ⟪ket i,state N p 0 (U (ket j))⟫_ℂ
  have hs : ⟪state N p 0 (ket i),U (ket j)⟫_ℂ = ⟪ket i,state N p 0 (U (ket j))⟫_ℂ :=
    symmetric (law p) 0 _ _
  rw [←hs,state_ket,state_ket,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  by_cases h : level i = level j
  · rw [law_level p h]
  · rw [off_level hX i j h,mul_zero,mul_zero]

theorem stationary (hX : Commute U (jx N)) (hu : U * star U = 1) (p : ℝ) :
    evolve U (state N p 0) = state N p 0 := by
  rw [evolve,(commutes_product hX p).eq,mul_assoc,hu,mul_one]

theorem exp_commuting {V : Op N} (h : Commute U V) :
    NormedSpace.exp (U+V) = NormedSpace.exp U*NormedSpace.exp V :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    (by rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ]; exact Set.mem_univ _)
    (by rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ]; exact Set.mem_univ _)

theorem propagator_unitary (hA : A.toLinearMap.IsSymmetric) (t : ℝ) :
    propagator A t ∈ unitary (Op N) := by
  have hs : star A = A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA
  let T := (-Complex.I*(t:ℂ)) • A
  have ht : star T = -T := by
    unfold T
    rw [star_smul,hs,Complex.star_def,map_mul,map_neg,
      Complex.conj_I,Complex.conj_ofReal,neg_neg,neg_mul]
    apply ContinuousLinearMap.ext
    intro x
    rw [neg_apply,smul_apply,smul_apply,neg_smul,neg_neg]
  change NormedSpace.exp T ∈ _
  rw [Unitary.mem_iff,NormedSpace.star_exp,ht,
    ←exp_commuting (Commute.refl T).neg_left,←exp_commuting (Commute.refl T).neg_right,
    neg_add_cancel,add_neg_cancel,NormedSpace.exp_zero]
  exact ⟨rfl,rfl⟩

theorem propagator_commutes (h : Commute A U) (t : ℝ) :
    Commute (propagator A t) U := (HybridQuench.commute_scalar h _).exp_left

theorem twist_commutes (h : Commute U (jz N)) (μ : ℝ) : Commute U (twist N μ) :=
  (propagator_commutes (h.pow_right 2).symm μ).symm

end Squeezing.Mixed
