import Kpz.ThermalRegister.LeviCartan

/-!
# Root contributions to a Levi Casimir

On a Levi highest vector the positive root terms vanish on the
right. For each grade-zero root it remains to commute the positive
generator past the transformed negative generator. Invariance of
the form makes this the transform of the usual coroot.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}
variable [NeZero d] {B : Rep S.𝔤 (Fin N)} {A : Rep S.𝔤 (Fin n)}
  {U : RootBasis A L J} {M : One N} {v : Fin N → ℂ}

variable [Nonempty J]

lemma root_line (D : RootFrame R ρ) {Y : One n} (hy : Y ∈ lieImage V) (j : J)
    (hw : R.AdjointWeight Y (R.rootWeight j)) :
    ∃ z : ℂ, Y = z • R.E j := by
  classical
  obtain ⟨u,hu⟩ := D.chamber
  have hh (a : L) : ntr (R.H a * Y) = 0 := by
    apply hw.orthogonal (R.adjoint_cartan a)
    obtain ⟨b,hb⟩ := R.nonzero j
    rw [neg_zero]
    exact fun h => hb (congrFun h b)
  have hp (k : J) : ntr (R.E k * Y) = 0 := by
    apply hw.orthogonal (R.adjoint_raise k)
    intro e
    have h : R.values u j = -R.values u k := by
      change u ⬝ᵥ R.rootWeight j = -(u ⬝ᵥ R.rootWeight k)
      rw [e,dotProduct_neg]
    linarith [hu j,hu k]
  have hm (k : J) (hk : k ≠ j) : ntr (R.F k * Y) = 0 := by
    apply hw.orthogonal (R.adjoint_lower k)
    rw [neg_neg]
    exact D.distinct.ne hk.symm
  have he := R.lie_expansion hy
  simp only [hh,hp,zero_smul,sum_const_zero,zero_add,add_zero] at he
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [hm k hk,zero_smul]) (by simp)] at he
  refine ⟨(V.cT:ℂ)⁻¹ * ntr (R.F j * Y),?_⟩
  rw [← smul_smul,← he,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr D.positive.ne')]

lemma LeviForm.raising (D : LeviForm B x M) (hb : IsAdjoint B)
    (H : RootFrame U ρ) (hx : A.act x = U.linearH ω) (j : J) :
    ∃ z : ℂ, A.lc (M *ᵥ eVec U j) = z • U.E j := by
  refine root_line H (LinearMap.mem_range_self A.lc _) j fun a => ?_
  have he : B.lc (hVec U a) *ᵥ eVec U j = (U.w a j:ℂ) • eVec U j := by
    apply A.lc_injective H.positive.ne'
    rw [adjoint_lc hb,map_smul,hVec_lc H.positive.ne',eVec_lc H.positive.ne',U.eig]
  rw [D.cartan hb H.positive.ne' hx,he,mulVec_smul,map_smul]
  rfl

lemma LeviForm.coroot (D : LeviForm B x M) (hb : IsAdjoint B)
    (H : RootFrame U ρ) (hx : A.act x = U.linearH ω) (j : J)
    (hj : ω ⬝ᵥ U.rootWeight j = 0) :
    adM (U.E j) (A.lc (M *ᵥ fVec U j)) = A.lc (M *ᵥ cVec U (U.rootWeight j)) := by
  have hv : B.act x *ᵥ eVec U j = 0 := by
    rw [adjoint_act hb,ad_eVec H.positive.ne' hx,hj,Complex.ofReal_zero,zero_smul]
  have he : B.lc (eVec U j) *ᵥ fVec U j = cVec U (U.rootWeight j) := by
    apply A.lc_injective H.positive.ne'
    rw [adjoint_lc hb,eVec_lc H.positive.ne',fVec_lc H.positive.ne',H.coroot,
      cVec_lc H.positive.ne']
  rw [← eVec_lc H.positive.ne' U j,D.covariance hb A hv,he]

lemma LeviForm.root_contribution (D : LeviForm B x M) (hb : IsAdjoint B)
    (H : RootFrame U ρ) (hx : A.act x = U.linearH ω)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hr : ∀ j, U.values ω j = 0 → U.E j * X = 0) (j : J) :
    (U.F j * A.lc (M *ᵥ eVec U j) + U.E j * A.lc (M *ᵥ fVec U j)) * X =
      if ω ⬝ᵥ U.rootWeight j = 0 then A.lc (M *ᵥ cVec U (U.rootWeight j)) * X
      else 0 := by
  rcases hc j with hj|hj
  · obtain ⟨z,hz⟩ := D.raising hb H hx j
    have he := D.coroot hb H hx j hj
    rw [ad_apply,sub_eq_iff_eq_add] at he
    rw [ite_eq_left hj,hz,he,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc,
      Matrix.smul_mul,hr j hj,smul_zero,Matrix.mul_zero,zero_add,
      Matrix.mul_assoc (A.lc _),hr j hj,Matrix.mul_zero,add_zero]
  have he : M *ᵥ eVec U j = 0 := by
    have h : B.act x *ᵥ eVec U j = eVec U j := by
      rw [adjoint_act hb,ad_eVec H.positive.ne' hx,hj,Complex.ofReal_one,one_smul]
    rw [← h,mulVec_mulVec,D.supported,zero_mulVec]
  have hf : M *ᵥ fVec U j = 0 := by
    have h : B.act x *ᵥ fVec U j = - fVec U j := by
      rw [adjoint_act hb,ad_fVec H.positive.ne' hx,hj,Complex.ofReal_one,neg_smul,one_smul]
    rw [← neg_neg (fVec U j),← h,mulVec_neg,mulVec_mulVec,D.supported,zero_mulVec,neg_zero]
  simp [he,hf,hj]

end Kpz.ThermalRegister.Casimir
