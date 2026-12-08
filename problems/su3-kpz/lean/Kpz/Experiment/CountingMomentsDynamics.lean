import Kpz.Experiment.CountingMomentsLocal

/-! Differential estimates on the charge commutators of the finite spin propagator. -/
noncomputable section
open Matrix Real Set
open scoped Matrix.Norms.L2Operator
namespace Kpz.Experiment

open Kpz.Rows.Finite
open Kpz.Lax
variable {d : ℕ} [NeZero d]

section Commutators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma com_mul (Q X Y : Matrix ι ι ℂ) :
    chargeCom Q (X*Y) = chargeCom Q X*Y + X*chargeCom Q Y := by
  unfold chargeCom; simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]; abel
private lemma com_add (Q X Y : Matrix ι ι ℂ) :
    chargeCom Q (X+Y) = chargeCom Q X+chargeCom Q Y := by
  unfold chargeCom; simp only [Matrix.add_mul,Matrix.mul_add]; abel
private lemma com_smul (Q X : Matrix ι ι ℂ) (z : ℂ) :
    chargeCom Q (z • X) = z • chargeCom Q X := by
  simp only [chargeCom,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
private lemma com_one (Q : Matrix ι ι ℂ) : chargeCom Q 1 = 0 := by simp [chargeCom]
private lemma com_hasDerivAt (Q : Matrix ι ι ℂ) {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ}
    {s : ℝ} (h : HasDerivAt f f' s) : HasDerivAt (fun t => chargeCom Q (f t)) (chargeCom Q f') s :=
  (h.const_mul Q).sub (h.mul_const Q)
end Commutators

private lemma speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F F' : ℝ → E} {C t : ℝ}
    (hzero : F 0=0) (hf : ∀ s, HasDerivAt F (F' s) s) (hc : ∀ s ∈ uIcc 0 t, ‖F' s‖ ≤ C) :
    ‖F t‖ ≤ C*|t| := by
  have h := (convex_uIcc (𝕜:=ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf s).hasDerivWithinAt) hc left_mem_uIcc right_mem_uIcc
  simpa [hzero,Real.norm_eq_abs] using h

/-- The second commutator of the finite propagator is bounded independently of the number of sites. -/
theorem spin_second_commutator_norm (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (t : ℝ) :
    ‖chargeCom (leftCharge q n) (chargeCom (leftCharge q n) (spinUnitary d (2*n) t))‖
      ≤ (4*‖q‖^2 + 8*‖q‖^2*|t|) * |t| := by
  let Q := leftCharge q n
  let H := HI d (2*n)
  let A := Complex.I • H
  let V := spinUnitary d (2*n)
  let B := chargeCom Q A
  let D := chargeCom Q B
  obtain ⟨h₁,h₂⟩ := cut_commutator_norms q n
  have hB : ‖B‖ ≤ 2*‖q‖ := by simpa only [B,A,com_smul,norm_smul,Complex.norm_I,one_mul] using h₁
  have hD : ‖D‖ ≤ 4*‖q‖^2 := by simpa only [D,B,A,com_smul,norm_smul,Complex.norm_I,one_mul] using h₂
  have v₁ (s : ℝ) : HasDerivAt V (A*V s) s := hasDerivAt_exp_smul_const' A s
  have v₂ (s : ℝ) : HasDerivAt (fun t => V (-t)) (-(V (-s)*A)) s := by
    have h : HasDerivAt V (V (-s)*A) (-s) := hasDerivAt_exp_smul_const A (-s)
    apply (h.scomp s (hasDerivAt_neg' s)).congr_deriv; exact neg_one_smul ℝ _
  let v := fun s => chargeCom Q (V s)
  let w := fun s => chargeCom Q (v s)
  have dv (s : ℝ) : HasDerivAt v (B*V s+A*v s) s := by
    simpa only [com_mul] using com_hasDerivAt Q (v₁ s)
  have dw (s : ℝ) : HasDerivAt w ((D*V s+B*v s)+(B*v s+A*w s)) s := by
    simpa only [com_add,com_mul] using com_hasDerivAt Q (dv s)
  have dF (s : ℝ) : HasDerivAt (fun t => V (-t)*v t) (V (-s)*(B*V s)) s := by
    apply ((v₂ s).mul (dv s)).congr_deriv
    simp only [Matrix.neg_mul,Matrix.mul_add,Matrix.mul_assoc]; abel
  have vbound (s : ℝ) : ‖v s‖ ≤ 2*‖q‖ * |s| := by
    have h := speed (t:=s) (by simp [V,v,spinUnitary_zero,com_one]) dF (C:=2*‖q‖)
      (fun r _ => by rw [CStarRing.norm_mem_unitary_mul _ (spinUnitary_mem_unitary (-r)),
        CStarRing.norm_mul_mem_unitary _ (spinUnitary_mem_unitary r)]; exact hB)
    rwa [CStarRing.norm_mem_unitary_mul _ (spinUnitary_mem_unitary (-s))] at h
  have dG (s : ℝ) : HasDerivAt (fun t => V (-t)*w t) (V (-s)*((D*V s+B*v s)+B*v s)) s := by
    apply ((v₂ s).mul (dw s)).congr_deriv
    simp only [Matrix.neg_mul,Matrix.mul_add,Matrix.mul_assoc]; abel
  have h := speed (t:=t) (by simp [V,w,v,spinUnitary_zero,com_one,chargeCom]) dG
    (C:=4*‖q‖^2+8*‖q‖^2*|t|) (fun r hr => by
      rw [CStarRing.norm_mem_unitary_mul _ (spinUnitary_mem_unitary (-r))]
      have ha : |r| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hr
      have hm : ‖B*v r‖ ≤ (2*‖q‖)*(2*‖q‖*|t|) := by
        apply (norm_mul_le ..).trans (mul_le_mul hB ((vbound r).trans _) (norm_nonneg _) (by positivity))
        gcongr
      have hDv : ‖D*V r‖ ≤ 4*‖q‖^2 := by rw [CStarRing.norm_mul_mem_unitary _ (spinUnitary_mem_unitary r)]; exact hD
      linarith only [norm_add_le (D*V r+B*v r) (B*v r),norm_add_le (D*V r) (B*v r), hDv,hm])
  rwa [CStarRing.norm_mem_unitary_mul _ (spinUnitary_mem_unitary (-t))] at h

end Kpz.Experiment

