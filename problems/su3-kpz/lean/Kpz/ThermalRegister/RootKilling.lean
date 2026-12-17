import Kpz.ThermalRegister.RootString
import Kpz.ThermalRegister.LeviBranch

/-!
# The Killing forms of the full algebra and the Levi subalgebra

Grouping the positive and negative contributions to the adjoint trace
gives the factor two in the root formula. Inserting the projection
onto grade zero restricts the same formula to the Levi roots.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}

abbrev GradeIndex (w : J → L → ℝ) (ω : L → ℝ) (c : ℝ) :=
  {j : J // ω ⬝ᵥ w j = c}

def gradeRoots (w : J → L → ℝ) (ω : L → ℝ) (c : ℝ) :
    GradeIndex w ω c → L → ℝ := fun j => w j

def gradeHalf (w : J → L → ℝ) (ω : L → ℝ) : L → ℝ :=
  (2:ℝ)⁻¹ • ∑ j, gradeRoots w ω 0 j

lemma sum_grade {A : Type} [AddCommMonoid A] (w : J → L → ℝ) (ω : L → ℝ)
    (c : ℝ) (f : J → A) :
    (∑ j : GradeIndex w ω c, f j) =
      ∑ j : J, if ω ⬝ᵥ w j = c then f j else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun _ => by simp) _).symm

lemma split_grade {A : Type} [AddCommMonoid A] {w : J → L → ℝ}
    (hc : ∀ j, ω ⬝ᵥ w j = 0 ∨ ω ⬝ᵥ w j = 1) (f : J → A) :
    (∑ j, f j) = (∑ j : GradeIndex w ω 0, f j) + ∑ j : GradeIndex w ω 1, f j := by
  rw [sum_grade,sum_grade,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases hc j with h|h <;> simp [h]

lemma half_grade (w : J → L → ℝ) (ω : L → ℝ) :
    ∑ j, gradeRoots w ω 0 j = (2:ℝ) • gradeHalf w ω := by
  rw [gradeHalf,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma grade_perp (w : J → L → ℝ) (ω : L → ℝ) :
    gradeHalf w ω ⬝ᵥ ω = 0 := by
  rw [gradeHalf,smul_dotProduct,sum_dotProduct]
  have h (j : GradeIndex w ω 0) : gradeRoots w ω 0 j ⬝ᵥ ω = 0 :=
    (dotProduct_comm _ _).trans j.property
  simp [h]

variable [Nonempty J]

lemma trace_root_values (D : RootFrame R ρ) {M : One N} (v : J → ℂ)
    (hh : ∀ a, M *ᵥ hVec R a = 0)
    (he : ∀ j, M *ᵥ eVec R j = v j • eVec R j)
    (hf : ∀ j, M *ᵥ fVec R j = v j • fVec R j) :
    trace M = 2 * ∑ j, v j := by
  rw [coords_trace R D.positive.ne']
  simp only [hh,he,hf,zero_dotProduct,sum_const_zero,zero_add,smul_dotProduct,
    ef_norm D,fun j => dotProduct_comm (fVec R j) (eVec R j),smul_eq_mul,mul_one,
    sum_add_distrib,two_mul]

lemma trace_root_pair (D : RootFrame R ρ)
    {u v : L → ℝ} {x y : Fin N → ℝ} (hx : V.act x = R.linearH u)
    (hy : V.act y = R.linearH v) :
    trace (adH G x * adH G y) = (leviKilling R.rootWeight u v:ℂ) := by
  rw [leviKilling,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum]
  apply trace_root_values D
  · intro a
    rw [← mulVec_mulVec,ad_hVec D.positive.ne' hy,mulVec_zero]
  · intro j
    rw [← mulVec_mulVec,ad_eVec D.positive.ne' hy,mulVec_smul,
      ad_eVec D.positive.ne' hx,smul_smul,Complex.ofReal_mul,
      dotProduct_comm u,dotProduct_comm v,mul_comm]
  intro j
  rw [← mulVec_mulVec,ad_fVec D.positive.ne' hy,mulVec_smul,
    ad_fVec D.positive.ne' hx,smul_smul,neg_mul_neg,Complex.ofReal_mul,
    dotProduct_comm u,dotProduct_comm v,mul_comm]

variable {A : Rep S.𝔤 (Fin n)} {U : RootBasis A L J} {B : Rep S.𝔤 (Fin N)}

lemma adjoint_trace_pair (hb : IsAdjoint B) (x y : Fin N → ℝ) :
    trace (adH S.𝔤 x * adH S.𝔤 y) = ((S.𝔤.Cadj*(x ⬝ᵥ y):ℝ):ℂ) := by
  let _ : NeZero d := ⟨by have := S.two_le; omega⟩
  rw [← adjoint_act hb,← adjoint_act hb,B.act_eq_lc y,Rep.act,
    Finset.sum_mul,Matrix.trace_sum,dotProduct]
  simp only [smul_mul_assoc,Matrix.trace_smul,trace_gen hb,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma full_killing (D : RootFrame U ρ) (hw : FullRank U.rootWeight)
    (u v : L → ℝ) :
    S.𝔤.Cadj*(u ⬝ᵥ v) = leviKilling U.rootWeight u v := by
  have hx := direction_act U D.positive.ne' u
  have hy := direction_act U D.positive.ne' v
  have ht := trace_root_pair D hx hy
  rw [adjoint_trace_pair (adjointRep_isAdjoint S),direction_pair D hw hx hy] at ht
  exact Complex.ofReal_injective ht


theorem grading_roots {I : Type} [Fintype I] (D : RootFrame U ρ)
    (hw : FullRank U.rootWeight) (hω : DominantRay ω ρ)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    {Γ : LongRoots I L} (hp : ∀ i, ω ⬝ᵥ Γ.γ i = 1)
    (ht : ∀ i, ∃ j, U.rootWeight j = Γ.γ i) :
    GradingRoots Γ (gradeRoots U.rootWeight ω 0) (gradeRoots U.rootWeight ω 1)
      ω ρ (gradeHalf U.rootWeight ω) S.𝔤.Cadj := by
  have hs (i : I) : ∃ j, gradeRoots U.rootWeight ω 1 j = Γ.γ i := by
    obtain ⟨j,hj⟩ := ht i
    exact ⟨⟨j,by rw [hj,hp]⟩,hj⟩
  refine ⟨hω,grade_perp _ _,fun i => (dotProduct_comm _ _).trans (hp i),
    fun j => (dotProduct_comm _ _).trans j.property,
    fun j => (dotProduct_comm _ _).trans j.property,?_,hs,?_⟩
  · intro i j
    obtain ⟨k,hk⟩ := hs i
    rw [← hk]
    exact grade_integral D hc k j k.property j.property (by
      change gradeRoots U.rootWeight ω 1 k ⬝ᵥ gradeRoots U.rootWeight ω 1 k = 2
      rw [hk,Γ.norm])
  intro u v
  rw [full_killing D hw,leviKilling,split_grade hc,mul_add]
  rfl

end Kpz.ThermalRegister.Casimir
