import Kpz.ThermalRegister.RootMetric

/-!
# Root strings in a three-step grading

For a long root γ and any root β both of grade one, raising β
by γ gives zero. Lowering three times also gives zero. The first
vanishing term of this string fixes the scalar product at 0, 1 or 2.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}

lemma outside_grade (hV : V.cT ≠ 0)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    {M : One n} (hm : M ∈ lieImage V) {z : ℂ}
    (he : adM (R.linearH ω) M = z • M) (hz : z*z*z ≠ z) : M = 0 := by
  let W := adH G (direction R ω)
  have hW : W*W*W = W := grade_cubic hV (direction_act R hV ω) hc
  have ht : W *ᵥ coords V M = z • coords V M := by
    rw [show W = adH G (direction R ω) from rfl,ad_coords hV hm,
      direction_act R hV,he,map_smul]
  have h := congrArg (fun U => U *ᵥ coords V M) hW
  simp only [← mulVec_mulVec,ht,mulVec_smul,smul_smul] at h
  by_contra hn
  have hne : coords V M ≠ 0 := by
    intro h₀
    apply hn
    rw [← lc_coords hV hm,h₀,map_zero]
  exact hz (by rw [mul_assoc]; exact smul_left_injective ℂ hne h)

lemma grade_bracket {U M P : One n} {a b : ℂ}
    (hm : adM U M = a • M) (hp : adM U P = b • P) :
    adM U (adM M P) = (a+b) • adM M P := by
  rw [ad_derivation,hm,hp,ad_smul_left,map_smul,add_smul]

lemma short_string {E F U : One n} {a : ℝ}
    (hu : U ≠ 0) (h₀ : adM E U = 0)
    (h₃ : adM F (adM F (adM F U)) = 0)
    (hh : adM (adM E F) U = (a:ℂ) • U)
    (hf : adM (adM E F) F = (-2:ℂ) • F) :
    ∃ k : ℕ, a = k := by
  have he : adM E (adM F U) = (a:ℂ) • U := by
    rw [ad_derivation,hh,h₀,map_zero,add_zero]
  by_cases h₁ : adM F U = 0
  · rw [h₁,map_zero] at he
    have h := Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right hu)
    exact ⟨0,by simpa using h⟩
  have he' : adM E (adM F (adM F U)) = (-2+(a:ℂ)+a) • adM F U := by
    rw [ad_derivation,grade_bracket hf hh,he,map_smul,← add_smul]
  by_cases h₂ : adM F (adM F U) = 0
  · rw [h₂,map_zero] at he'
    have h := (smul_eq_zero.mp he'.symm).resolve_right h₁
    refine ⟨1,?_⟩
    norm_num
    have ht : -2 + a + a = 0 := by exact_mod_cast h
    linarith
  have he'' : adM E (adM F (adM F (adM F U))) =
      (-2+(-2+(a:ℂ))+(-2+a+a)) • adM F (adM F U) := by
    rw [ad_derivation,grade_bracket hf (grade_bracket hf hh),he',map_smul,← add_smul]
  rw [h₃,map_zero] at he''
  have h := (smul_eq_zero.mp he''.symm).resolve_right h₂
  refine ⟨2,?_⟩
  norm_num
  have ht : -2+(-2+a)+(-2+a+a)=0 := by exact_mod_cast h
  linarith

theorem grade_integral [Nonempty J] (D : RootFrame R ρ)
    (hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1)
    (i j : J) (hi : ω ⬝ᵥ R.rootWeight i = 1) (hj : ω ⬝ᵥ R.rootWeight j = 1)
    (hn : R.rootWeight i ⬝ᵥ R.rootWeight i = 2) :
    ∃ k : ℕ, R.rootWeight i ⬝ᵥ R.rootWeight j = k := by
  have hF : R.F i ∈ lieImage V := lieImage_star (R.root i)
  have he (i : J) (h : ω ⬝ᵥ R.rootWeight i = 1) :
      adM (R.linearH ω) (R.E i) = (1:ℂ) • R.E i := by
    rw [R.linearH_eig,show R.values ω i = 1 from h,Complex.ofReal_one]
  have hf : adM (R.linearH ω) (R.F i) = (-1:ℂ) • R.F i := by
    rw [linearH_lower,show R.values ω i = 1 from hi,Complex.ofReal_one]
  refine short_string (F:=R.F i) (E:=R.E i) (D.faithful j) ?_ ?_ ?_ ?_
  · exact outside_grade D.positive.ne' hc (lieImage_ad (R.root i) (R.root j))
      (grade_bracket (he i hi) (he j hj)) (by norm_num)
  · exact outside_grade D.positive.ne' hc
      (lieImage_ad hF (lieImage_ad hF (lieImage_ad hF (R.root j))))
      (grade_bracket hf (grade_bracket hf (grade_bracket hf (he j hj)))) (by norm_num)
  · rw [D.coroot,R.linearH_eig]
    rfl
  rw [D.coroot,linearH_lower,show R.values (R.rootWeight i) i = 2 from hn]
  norm_num

end Kpz.ThermalRegister.Casimir
