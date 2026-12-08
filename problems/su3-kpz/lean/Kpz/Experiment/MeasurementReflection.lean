import Kpz.Experiment.MeasurementProjectors
import Kpz.Experiment.MeasurementSectors

/-! The transfer-record theorem for commuting Hermitian physical observables. -/
noncomputable section
open Matrix Finset MeasureTheory Unitary
open scoped ComplexOrder
namespace Kpz.Experiment
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {T A : Matrix ι ι ℂ}

private def joint (hT : T.IsHermitian) (hA : A.IsHermitian) (s a : ℝ) :=
  outcomeProj hT s * outcomeProj hA a

private lemma joint_comm (hT : T.IsHermitian) (hA : A.IsHermitian) (hc : Commute T A) (s a : ℝ) :
    Commute (outcomeProj hT s) (outcomeProj hA a) :=
  outcomeProj_commute hT ((outcomeProj_commute hA hc.symm a).symm) s

private lemma joint_herm (hT : T.IsHermitian) (hA : A.IsHermitian) (hc : Commute T A) (s a : ℝ) :
    (joint hT hA s a)ᴴ = joint hT hA s a := by
  rw [joint,conjTranspose_mul,outcomeProj_herm,outcomeProj_herm,(joint_comm hT hA hc s a).eq]

private lemma joint_ev (hT : T.IsHermitian) (hA : A.IsHermitian) (hc : Commute T A) (s a : ℝ) :
    T * joint hT hA s a = (s:ℂ) • joint hT hA s a ∧
    A * joint hT hA s a = (a:ℂ) • joint hT hA s a := by
  constructor
  · rw [joint,← Matrix.mul_assoc,outcomeProj_eigen,Matrix.smul_mul]
  · rw [joint,(joint_comm hT hA hc s a).eq,← Matrix.mul_assoc,outcomeProj_eigen,Matrix.smul_mul]

private lemma joint_range (hT : T.IsHermitian) (hA : A.IsHermitian) {s a : ℝ} {X : Matrix ι ι ℂ}
    (hs : T*X=(s:ℂ) • X) (ha : A*X=(a:ℂ) • X) : joint hT hA s a * X=X := by
  rw [joint,Matrix.mul_assoc,outcomeProj_range hA ha,outcomeProj_range hT hs]

private lemma reflected_range (F : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ)
    (hT : T.IsHermitian) (hA : A.IsHermitian) (hc : Commute T A)
    (hFT : F T=T) (hFA : F A=T-A) (s a : ℝ) :
    joint hT hA s (s-a) * F (joint hT hA s a) = F (joint hT hA s a) := by
  let X := joint hT hA s a
  obtain ⟨hs,ha⟩ := joint_ev hT hA hc s a
  have e₁ : T*F X = (s:ℂ) • F X := by rw [← hFT,← map_mul,hs,map_smul]
  have e₂ : (T-A)*F X = (a:ℂ) • F X := by rw [← hFA,← map_mul,ha,map_smul]
  apply joint_range hT hA e₁
  rw [Matrix.sub_mul,e₁] at e₂
  rw [Complex.ofReal_sub,sub_smul]
  abel_nf at *
  linear_combination (norm := abel) -e₂

/-- Reflection of the joint spectral projector follows from reflection of the two observables. -/
theorem reflection_joint_projector (F : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ)
    (hT : T.IsHermitian) (hA : A.IsHermitian) (hc : Commute T A)
    (hFT : F T=T) (hFA : F A=T-A) (s a : ℝ) :
    F (joint hT hA s a) = joint hT hA s (s-a) := by
  let X := joint hT hA s a
  let Y := joint hT hA s (s-a)
  have L : Y * F X = F X := reflected_range F hT hA hc hFT hFA s a
  have hbT : F.symm T=T := F.injective (by change F (F.symm T)=F T; rw [F.apply_symm_apply,hFT])
  have hbA : F.symm A=T-A := F.injective (by change F (F.symm A)=F (T-A); rw [F.apply_symm_apply,map_sub,hFT,hFA]; abel)
  have H := reflected_range F.symm hT hA hc hbT hbA s (s-a)
  rw [sub_sub_cancel] at H
  have H' := congrArg F H
  rw [map_mul,F.apply_symm_apply] at H'
  have R : F X * Y=Y := H'
  have L' := congrArg (fun M : Matrix ι ι ℂ => Mᴴ) L
  have HX : (F X)ᴴ = F X := by change star (F X) = _; rw [← map_star]; exact congrArg F (joint_herm hT hA hc s a)
  have HY : Yᴴ=Y := joint_herm hT hA hc s (s-a)
  change (Y * F X)ᴴ = (F X)ᴴ at L'
  rw [conjTranspose_mul,HX,HY] at L'
  exact L'.symm.trans R

private def reflectOutcome (C : Finset ℝ) (s : ℝ) (a : C) : C :=
  if h : s-a ∈ C then ⟨s-a,h⟩ else a

private def reflectPerm (C : Finset ℝ) (s : ℝ) : C ≃ C where
  toFun := reflectOutcome C s
  invFun := reflectOutcome C s
  left_inv a := by by_cases h : s-a ∈ C <;> simp [reflectOutcome,h,a.property]
  right_inv a := by by_cases h : s-a ∈ C <;> simp [reflectOutcome,h,a.property]

/-- The manuscript's finite sign theorem. The hypotheses concern only the observables,
the unitary reflection, the initial state and the intervening dynamics. -/
theorem measured_record_sign_symmetry (hT : T.IsHermitian) (hA : A.IsHermitian) (hc : Commute T A)
    (R : unitary (Matrix ι ι ℂ)) (hRT : conjStarAlgAut ℂ _ R T = T)
    (hRA : conjStarAlgAut ℂ _ R A = T-A) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hRρ : conjStarAlgAut ℂ _ R ρ=ρ) {m : ℕ} (V : Fin m → Matrix ι ι ℂ)
    (hV : ∀ i, Commute T (V i)) (hRV : ∀ i, conjStarAlgAut ℂ _ R (V i)=V i) :
    let P := fun a : outcomeValues hA => outcomeProj hA a
    (recordLaw ρ P Subtype.val V).map Neg.neg = recordLaw ρ P Subtype.val V := by
  let F := conjStarAlgAut ℂ (Matrix ι ι ℂ) R
  let C := outcomeValues hA
  have hzero (s a : ℝ) (h : s-a ∉ C) : joint hT hA s a=0 := by
    apply F.injective
    change F (joint hT hA s a)= F 0
    rw [reflection_joint_projector F hT hA hc hRT hRA,map_zero,joint,outcomeProj_zero hA h,mul_zero]
  apply transfer_record_sign_symmetry (E:=fun s : outcomeValues hT => outcomeProj hT s) _ _ (outcomeProj_sum hT)
    (P:=fun a : C => outcomeProj hA a) _ R (fun s => reflectPerm C s) _ hρ hRρ _ Subtype.val _ V _ hRV
  · intro s; exact outcomeProj_herm hT s
  · intro s; exact outcomeProj_idem hT s
  · intro s a; exact joint_comm hT hA hc s a
  · intro s a
    change F (joint hT hA s a) = joint hT hA s (reflectOutcome C s a)
    by_cases h : (s:ℝ)-a ∈ C
    · simpa [reflectOutcome,h] using reflection_joint_projector F hT hA hc hRT hRA s a
    · rw [show reflectOutcome C s a=a by simp [reflectOutcome,h],hzero s a h,map_zero]
  · intro s a ha
    have h : (s:ℝ)-a ∈ C := by by_contra H; exact ha (hzero s a H)
    change (reflectOutcome C s a : ℝ)=_
    simp [reflectOutcome,h]
  · intro s i; exact outcomeProj_commute hT (hV i) s
/-- The normalized Lüders record in the density matrix is a probability and its joint
distribution is unchanged by reversing every transfer. -/
theorem measured_record_probability_and_sign (hT : T.IsHermitian) (hA : A.IsHermitian) (hc : Commute T A)
    (R : unitary (Matrix ι ι ℂ)) (hRT : conjStarAlgAut ℂ _ R T = T)
    (hRA : conjStarAlgAut ℂ _ R A = T-A) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (htr : (trace ρ).re=1) (hRρ : conjStarAlgAut ℂ _ R ρ=ρ)
    {m : ℕ} (V : Fin m → unitary (Matrix ι ι ℂ)) (hV : ∀ i, Commute T (V i : Matrix ι ι ℂ))
    (hRV : ∀ i, conjStarAlgAut ℂ _ R (V i : Matrix ι ι ℂ)=(V i : Matrix ι ι ℂ)) :
    let P := fun a : outcomeValues hA => outcomeProj hA a
    let μ := recordLaw ρ P Subtype.val (fun i => (V i : Matrix ι ι ℂ))
    IsProbabilityMeasure μ ∧ μ.map Neg.neg=μ := by
  constructor
  · apply recordLaw_prob hρ htr _ _ (outcomeProj_sum hA) _ _ (fun i => Unitary.coe_star_mul_self (V i))
    intro a
    rw [outcomeProj_herm,outcomeProj_idem]
  · exact measured_record_sign_symmetry hT hA hc R hRT hRA hρ hRρ _ hV hRV

end Kpz.Experiment
