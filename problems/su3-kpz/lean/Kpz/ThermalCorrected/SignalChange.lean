import Kpz.ThermalCorrected.PlaneSignal
import Kpz.ThermalCorrected.WeightTrace

/-!
# Moving a spectral test along an approximate train

Conjugating the outgoing Hamiltonian makes the two measured
operators identical. The remaining energy difference controls
the real-time error and the change of state separately.
-/

noncomputable section

open Matrix MeasureTheory Filter Set Kpz.ThermalCurrent Kpz.ThermalState Kpz.Singlet Kpz.Lax
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

open timeSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ} {β L : ℝ}

open scoped Matrix.Norms.L2Operator
open Kpz.Yangian.Corrected.Window Weighted

namespace FiniteRow

variable [Nonempty ι] {μ : Measure ℝ} {T D t : ℝ}

omit [Nonempty ι] in
theorem real_change (hH : Hᴴ = H) (hK : Kᴴ = K) (Y : M ι) (ht : 0 ≤ t) :
    ‖evo H t Y - evo K t Y‖ ≤ 2*t*‖H-K‖*‖Y‖ := by
  rw [← evo_imaginary,← evo_imaginary,imaginary_difference]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=2*‖H-K‖*‖Y‖) ?_).trans_eq (by rw [sub_zero,abs_of_nonneg ht]; ring)
  intro u _
  rw [evo_imaginary,opnorm_evo hK,changeSource]
  refine (norm_comm_le _ _).trans_eq ?_
  rw [← smul_sub,norm_smul,Complex.norm_I,one_mul,evo_imaginary,opnorm_evo hH]

private theorem pair_bound (hH : Hᴴ = H) (β : ℝ) (J Y : M ι) :
    ‖symPair H β J Y‖ ≤ ‖J‖*‖Y‖ := by
  rw [symPair,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  refine (norm_add_le ..).trans ((add_le_add
    ((norm_gibbs_le _ _ _ hH).trans (norm_mul_le ..))
    ((norm_gibbs_le _ _ _ hH).trans (norm_mul_le ..))).trans_eq ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  ring

private theorem pair_change (hH : Hᴴ = H) (hK : Kᴴ = K) (β : ℝ) (J Y : M ι) :
    ‖symPair H β J Y - symPair K β J Y‖ ≤ 2*|β| *‖H-K‖*‖J‖*‖Y‖ := by
  rw [symPair,symPair,← sub_div,add_sub_add_comm,norm_div,Complex.norm_ofNat,
    div_le_iff₀ (by norm_num)]
  refine (norm_add_le ..).trans ((add_le_add
    ((WeightVariation.gibbs_lipschitz hH hK β _).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le ..) (by positivity)))
    ((WeightVariation.gibbs_lipschitz hH hK β _).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le ..) (by positivity)))).trans_eq ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  ring

theorem wave_change (hH : Hᴴ = H) (hK : Kᴴ = K) (β : ℝ) (J : M ι) (ht : 0 ≤ t) :
    ‖symPair H β J (evo H t J) - symPair K β J (evo K t J)‖ ≤
      2*(|β|+t)*‖H-K‖*‖J‖^2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (symPair H β J (evo K t J)) _).trans ?_
  have hd : symPair H β J (evo H t J) - symPair H β J (evo K t J) =
      symPair H β J (evo H t J - evo K t J) := by
    rw [symPair,symPair,symPair,mul_sub,sub_mul,gibbs_sub,gibbs_sub]
    ring
  rw [hd]
  refine (add_le_add ((pair_bound hH _ _ _).trans
    (mul_le_mul_of_nonneg_left (real_change hH hK J ht) (norm_nonneg _)))
    (pair_change hH hK β J _)).trans_eq ?_
  rw [opnorm_evo hK]
  ring

variable (U : unitary (M ι))

omit [Nonempty ι] in
theorem exact_slide (K E J : M ι) (β t : ℝ) :
    symPair (conjugate U⁻¹ E) β (conjugate U⁻¹ J)
        (evo (conjugate U⁻¹ K) t (conjugate U⁻¹ J)) =
      symPair E β J (evo K t J) := by
  let F := Unitary.conjStarAlgAut ℂ (M ι) U⁻¹
  have hF (X : M ι) : F X = conjugate U⁻¹ X := by
    unfold F
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hg (X : M ι) : gibbs (F E) β (F X) = gibbs E β X := by
    rw [hF,hF X]
    conv_lhs => rhs; rw [conjugate,inv_inv]
    change gibbs (conjugate U⁻¹ E) β ((U:M ι)ᴴ * X * U) = _
    apply Auxiliary.slide_gibbs _ _ U.2.1 U.2.2
    rw [SemiconjBy,conjugate,inv_inv,← mul_assoc,← mul_assoc]
    change (((U*U⁻¹:unitary (M ι)):M ι) * E) * U = _
    rw [mul_inv_cancel,Submonoid.coe_one,one_mul]
  have hu (u : ℝ) : F (expI K u) = expI (F K) u := by
    rw [expI,expI,← Complex.coe_smul,← Complex.coe_smul]
    let +nondep : NormedAlgebra ℚ (M ι) := .restrictScalars ℚ ℂ _
    have he := NormedSpace.map_exp F.toAlgEquiv.toAlgHom
      F.toAlgEquiv.toAlgHom.toLinearMap.continuous_of_finiteDimensional ((u:ℂ) • (Complex.I • K))
    change F (NormedSpace.exp _) = NormedSpace.exp (F _) at he
    rw [map_smul,map_smul] at he
    exact he
  have he : evo (F K) t (F J) = F (evo K t J) := by
    rw [evo,evo,map_mul,map_mul,hu,hu]
  rw [← hF E,← hF J,← hF K]
  rw [he,symPair,symPair,← star_eq_conjTranspose,← map_star,
    ← map_mul,← map_mul,hg,hg,star_eq_conjTranspose]

omit [Nonempty ι] in
theorem Signal.mono {J : M ι} {D' : ℝ} (h : Signal μ T D L β H K J)
    (ht : 0 < T) (hd : 0 ≤ D) (hd' : D ≤ D') : Signal μ T D' L β H K J := by
  intro t ht'
  exact (h t ht').trans (by gcongr)

theorem Signal.train {J A E : M ι} (h : Signal μ T D L β K E J)
    (hA : Aᴴ = A) (hHA : Commute H A)
    (hs : (A = H ∧ E = K) ∨ A = conjugate U⁻¹ E)
    (hH : Hᴴ = H) (hK : Kᴴ = K) (hl : 0 < L) (ht : 0 < T) (hd : 0 ≤ D)
    (he : 2*(|β|+T)*‖(U:M ι)*H-K*U‖*‖J‖^2*T^2 ≤ L) :
    Signal μ T (D+1) L β H A (conjugate U⁻¹ J) := by
  apply Signal.of_nonneg hH hA hHA hl
  intro t ht₁ ht₂
  have hh : (conjugate U⁻¹ K)ᴴ = conjugate U⁻¹ K := by
    rw [conjugate,inv_inv]
    change ((U:M ι)ᴴ * K * (U : M ι))ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hK,← mul_assoc]
    rfl
  have hpair (Y : M ι) :
      ‖symPair A β Y (evo H t Y) -
        symPair (conjugate U⁻¹ E) β Y (evo (conjugate U⁻¹ K) t Y)‖ ≤
          2*(|β|+t)*‖H-conjugate U⁻¹ K‖*‖Y‖^2 := by
    rcases hs with ⟨rfl,rfl⟩ | e
    · exact wave_change hA hh β Y ht₁
    rw [← e]
    have hw : symPair A β Y (evo H t Y) - symPair A β Y (evo (conjugate U⁻¹ K) t Y) =
        symPair A β Y (evo H t Y - evo (conjugate U⁻¹ K) t Y) := by
      rw [symPair,symPair,symPair,mul_sub,sub_mul,gibbs_sub,gibbs_sub]
      ring
    rw [hw]
    refine ((pair_bound hA _ _ _).trans
      (mul_le_mul_of_nonneg_left (real_change hH hh Y ht₁) (norm_nonneg _))).trans ?_
    calc _ = 2*t*‖H-conjugate U⁻¹ K‖*‖Y‖^2 := by ring
         _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (abs_nonneg _)
  have hb := hpair (conjugate U⁻¹ J)
  rw [exact_slide,change_energy,norm_conjugate] at hb
  have hg := (Complex.abs_re_le_norm _).trans hb
  rw [Complex.sub_re] at hg
  refine (abs_sub_le _ ((symPair E β J (evo K t J)).re / L) _).trans ?_
  refine (add_le_add (b:=(1:ℝ)/T^2) ?_ (h t (by rw [abs_of_nonneg ht₁]; exact ht₂))).trans ?_
  · rw [← sub_div,abs_div,abs_of_pos hl,div_le_div_iff₀ hl (by positivity),one_mul]
    refine (mul_le_mul_of_nonneg_right hg (sq_nonneg T)).trans ?_
    exact le_trans (by gcongr) he
  · rw [div_pow,div_pow,← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith

end FiniteRow
end Kpz.ThermalTransport
