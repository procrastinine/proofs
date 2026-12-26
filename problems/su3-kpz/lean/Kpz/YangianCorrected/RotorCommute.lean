import Kpz.YangianCorrected.RotorFrame
import Kpz.YangianCorrected.RotorBracket

/-!
# Commutators with the entries of a rotor

The entries of a rotor commute up to an error of the size of its rate. A matrix on some registers and a window that
follows the rotor therefore almost commutes with these entries.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

theorem exp_small {δ y : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hy : 0 ≤ y) : Real.exp (δ*y)-1 ≤ δ*(y*Real.exp y) := by
  have h₁ := Real.add_one_le_exp (-(δ*y))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg (δ*y))
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h₂
  have h₃ : Real.exp (δ*y) ≤ Real.exp y := Real.exp_le_exp.mpr (mul_le_of_le_one_left hy hδ₁)
  have h₄ : δ*y*Real.exp (δ*y) ≤ δ*y*Real.exp y := mul_le_mul_of_nonneg_left h₃ (by positivity)
  linarith

namespace Rotor
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {K δ : ℝ} (G : Rotor α K δ)

theorem entry_norm (i j : Fin 2) : ‖G.at' 0 i j‖ ≤ 1 := by
  refine (block_norm _ i j).trans ?_
  have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self (flatten (G.at' 0))
  rw [G.at_zero,G.unit,norm_one] at h₁
  rw [G.at_zero]
  nlinarith [norm_nonneg (flatten (G.coefficient 0))]

theorem entry_near (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (w : ℂ) (i j k l : Fin 2) :
    ‖⁅G.at' 0 i j,G.at' w k l⁆‖ ≤ (K+2*(‖w‖*Real.exp ‖w‖))*δ := by
  have h₁ : ⁅G.at' 0 i j,G.at' w k l⁆ = ⁅G.at' 0 i j,G.at' 0 k l⁆+⁅G.at' 0 i j,(G.at' w-G.at' 0) k l⁆ := by
    rw [← lie_add,Matrix.sub_apply,add_sub_cancel]
  have h₂ : ‖(G.at' w-G.at' 0) k l‖ ≤ δ*(‖w‖*Real.exp ‖w‖) := by
    refine (block_norm _ k l).trans ?_
    rw [map_sub]
    exact (G.at_near hδ w).trans (exp_small hδ hδ₁ (norm_nonneg w))
  have h₃ := G.entry_norm i j
  have h₄ : ‖⁅G.at' 0 i j,(G.at' w-G.at' 0) k l⁆‖ ≤ 2*(1*(δ*(‖w‖*Real.exp ‖w‖))) := by
    refine (lie_norm (G.at' 0 i j) ((G.at' w-G.at' 0) k l)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₃ h₂ (norm_nonneg _) zero_le_one) zero_le_two
  rw [h₁]
  refine (norm_add_le _ _).trans ((add_le_add (G.commutator_entry i j k l) h₄).trans_eq (by ring))

/-- The factor of one site of a string almost commutes with the entries of the rotor. -/
theorem place_near (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) {κ : Type} [Fintype κ] [DecidableEq κ] (a : κ) (w : ℂ) (i j : Fin 2) :
    ‖⁅auxHom α (κ → Fin 2) (G.at' 0 i j),amplify α (Strings.place a) (flatten (G.at' w))⁆‖ ≤ 4*(K+2*(‖w‖*Real.exp ‖w‖))*δ := by
  have h₁ (F : Mat α) (X : Block (Mat α)) : ⁅auxHom α (κ → Fin 2) F,amplify α (Strings.place a) (flatten X)⁆ =
      ∑ k, ∑ l, auxHom α (κ → Fin 2) ⁅F,X k l⁆*siteHom α (κ → Fin 2) (Strings.place a (Matrix.single k l 1)) := by
    have hk (X : Mat α) (Y : Mat (κ → Fin 2)) : X ⊗ₖ Y = auxHom α _ X*siteHom α _ Y := by
      rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rw [amplify_flatten,lie_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lie_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hk,Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul,Matrix.mul_assoc _ (siteHom α _ _),← aux_site_comm F]
    noncomm_ring
  have h₂ (k l : Fin 2) : ‖auxHom α (κ → Fin 2) ⁅G.at' 0 i j,G.at' w k l⁆*siteHom α (κ → Fin 2) (Strings.place a (Matrix.single k l 1))‖ ≤
      (K+2*(‖w‖*Real.exp ‖w‖))*δ := by
    have k₁ : ‖siteHom α (κ → Fin 2) (Strings.place a (Matrix.single k l 1))‖ ≤ 1 := by
      refine (NonUnitalStarAlgHom.norm_apply_le (Laurent.siteStar α (κ → Fin 2)) _).trans ?_
      refine (NonUnitalStarAlgHom.norm_apply_le (Strings.place a) _).trans ?_
      exact norm_unit k l
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) k₁).trans ?_
    exact (NonUnitalStarAlgHom.norm_apply_le (Laurent.auxStar α (κ → Fin 2)) _).trans (G.entry_near hδ hδ₁ w i j k l)
  rw [h₁]
  refine (norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun l _ => h₂ k l).trans_eq ?_
  simp only [Fin.sum_univ_two]
  ring

/-- The product of the rotor along a string almost commutes with the entries of the rotor. -/
theorem ribbon_near (hK : 0 ≤ K) {κ : Type} [Fintype κ] [DecidableEq κ] (l : Sites κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ}
    (G : Rotor α K δ), 0 ≤ δ → δ ≤ 1 → ∀ i j, ‖⁅auxHom α (κ → Fin 2) (G.at' 0 i j),G.ribbon l⁆‖ ≤ C*δ := by
  induction l with
  | nil =>
    refine ⟨0,le_rfl,fun G _ _ i j => ?_⟩
    change ‖⁅_,(1 : PairM _ (κ → Fin 2))⁆‖ ≤ _
    rw [Ring.lie_def,Matrix.mul_one,Matrix.one_mul,sub_self,norm_zero,zero_mul]
  | cons a l ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨m,b,u⟩ := a
    let w : ℂ := Complex.I*u/2
    let c := 4*(K+2*(‖w‖*Real.exp ‖w‖))
    have hc : 0 ≤ c := by positivity
    refine ⟨c*Real.exp (weight l)+Real.exp ‖w‖*C,by have := Real.exp_pos (weight l); positivity,fun {α} _ _ _ {δ} G hδ hδ₁ i j => ?_⟩
    let F := auxHom α (κ → Fin 2) (G.at' 0 i j)
    let A : PairM α (κ → Fin 2) := amplify α (Strings.place m) (flatten (G.at' w))
    let B : PairM α (κ → Fin 2) := G.ribbon l
    have hw : 0 ≤ weight l := List.sum_nonneg fun x hx => by
      obtain ⟨a,-,rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg _
    have hA : ‖A‖ ≤ Real.exp ‖w‖ := (NonUnitalStarAlgHom.norm_apply_le (amplify α (Strings.place m)) _).trans
      ((G.at_norm hδ w).trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg w) hδ₁)))
    have hB : ‖B‖ ≤ Real.exp (weight l) := (G.ribbon_norm hδ l).trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left hw hδ₁))
    have h₁ : ‖⁅F,A⁆‖ ≤ c*δ := G.place_near hδ hδ₁ m w i j
    have h₂ : ‖⁅F,B⁆‖ ≤ C*δ := h G hδ hδ₁ i j
    have hcδ : 0 ≤ c*δ := by positivity
    have h₃ : ‖⁅F,A⁆‖*‖B‖ ≤ c*δ*Real.exp (weight l) := mul_le_mul h₁ hB (norm_nonneg _) hcδ
    have h₄ : ‖A‖*‖⁅F,B⁆‖ ≤ Real.exp ‖w‖*(C*δ) := mul_le_mul hA h₂ (norm_nonneg _) (Real.exp_pos _).le
    cases b
    · change ‖⁅F,B*A⁆‖ ≤ _
      have h₅ : ⁅F,B*A⁆ = ⁅F,B⁆*A+B*⁅F,A⁆ := by simp only [Ring.lie_def]; noncomm_ring
      rw [h₅]
      refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      linarith
    · change ‖⁅F,A*B⁆‖ ≤ _
      have h₅ : ⁅F,A*B⁆ = ⁅F,A⁆*B+A*⁅F,B⁆ := by simp only [Ring.lie_def]; noncomm_ring
      rw [h₅]
      refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      linarith

end Rotor

namespace StringAtlas
variable {ω : Type} [Fintype ω] [DecidableEq ω] {S J : Triple (Mat ω)} (W : StringAtlas S J)

theorem chart_bracket {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {F M : Mat σ} {I E : Matrix σ ν ℂ} {F' B : Mat ν} {φ : ℂ}
    (hE : M*I = φ•(I*B)+E) (h : F*I = I*F') : ⁅F,M⁆*I = φ•(I*⁅F',B⁆)+(F*E-E*F') := by
  have l₁ : ⁅F,M⁆*I = F*(M*I)-M*(F*I) := by rw [Ring.lie_def,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  have l₂ : F*(I*B) = I*(F'*B) := by rw [← Matrix.mul_assoc,h,Matrix.mul_assoc]
  rw [l₁,h,← Matrix.mul_assoc M,hE,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,l₂,Matrix.mul_assoc I,Ring.lie_def,Matrix.mul_sub,smul_sub]
  abel

/-- A matrix that follows a rotor almost commutes with the entries of the rotor. -/
theorem follows_commute {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ ε : ℝ} (G : Rotor α K δ)
    {M : PairM α ω}, 0 ≤ δ → δ ≤ 1 → 0 ≤ ε → W.Follows G C ε M → ∀ i j, ‖⁅auxHom α ω (G.at' 0 i j),M⁆‖ ≤ A*(δ+ε) := by
  choose c hc h using fun e => Rotor.ribbon_near hK (W.sites e)
  let p (e : W.atlas.E) := (W.atlas.chart e).p
  let D := Real.exp (C+W.weight)
  let T (e : W.atlas.E) := D*‖W.q e‖*c e*‖p e‖+2*D*‖p e‖
  have hT (e : W.atlas.E) : 0 ≤ T e := by
    have := hc e
    have := Real.exp_pos (C+W.weight)
    positivity
  refine ⟨∑ e, T e,sum_nonneg fun e _ => hT e,fun {α} _ _ _ {δ ε} G M hδ hδ₁ hε hM i j => ?_⟩
  let F := auxHom α ω (G.at' 0 i j)
  have hF {ν : Type} [Fintype ν] [DecidableEq ν] : ‖auxHom α ν (G.at' 0 i j)‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le (Laurent.auxStar α ν) _).trans (G.entry_norm i j)
  have h₁ : ⁅F,M⁆ = ∑ e, ⁅F,M⁆*((1 : Mat α) ⊗ₖ W.q e)*((1 : Mat α) ⊗ₖ p e) := by
    have k₁ : ∑ e, ((1 : Mat α) ⊗ₖ W.q e)*((1 : Mat α) ⊗ₖ p e) = 1 := by
      have k₂ (e : W.atlas.E) : ((1 : Mat α) ⊗ₖ W.q e)*((1 : Mat α) ⊗ₖ p e) = siteHom α ω (W.q e*p e) := by
        rw [← mul_kronecker_mul,Matrix.one_mul]
        rfl
      simp only [k₂]
      rw [← map_sum]
      exact (congrArg (siteHom α ω) W.atlas.covers).trans (map_one _)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum,k₁,Matrix.mul_one]
  have h₂ (e : W.atlas.E) : ‖⁅F,M⁆*((1 : Mat α) ⊗ₖ W.q e)*((1 : Mat α) ⊗ₖ p e)‖ ≤ T e*(δ+ε) := by
    obtain ⟨φ,k₁,k₂⟩ := hM.chart e
    let I := (1 : Mat α) ⊗ₖ W.q e
    let B := G.ribbon (W.sites e)
    let F' := auxHom α ((W.atlas.chart e).κ → Fin 2) (G.at' 0 i j)
    let E := M*I-φ•(I*B)
    have hE : M*I = φ•(I*B)+E := (add_sub_cancel _ _).symm
    have k₃ : F*I = I*F' := by
      change (G.at' 0 i j ⊗ₖ (1 : Mat ω))*((1 : Mat α) ⊗ₖ W.q e) = ((1 : Mat α) ⊗ₖ W.q e)*(G.at' 0 i j ⊗ₖ (1 : Mat _))
      rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one,Matrix.one_mul]
    have k₄ : ⁅F,M⁆*I = φ•(I*⁅F',B⁆)+(F*E-E*F') := chart_bracket hE k₃
    have hw := W.weight_total
    have k₅ : ‖φ‖ ≤ D := by
      have l₁ := norm_le_norm_sub_add φ 1
      rw [norm_one] at l₁
      have l₂ : Real.exp (C*δ) ≤ D := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have k₆ : ‖E‖ ≤ D*ε := k₂.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right (add_nonneg hC hw) hδ₁)) hε)
    have k₇ : ‖φ•(I*⁅F',B⁆)‖ ≤ D*(‖W.q e‖*(c e*δ)) := by
      rw [norm_smul]
      refine mul_le_mul k₅ ((Matrix.l2_opNorm_mul _ _).trans ?_) (norm_nonneg _) (Real.exp_pos _).le
      exact mul_le_mul (norm_constant _) (h e G hδ hδ₁ i j) (norm_nonneg _) (norm_nonneg _)
    have k₈ : ‖F*E-E*F'‖ ≤ 2*(D*ε) := by
      refine (norm_sub_le _ _).trans ?_
      have l₁ : ‖F*E‖ ≤ 1*(D*ε) := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hF k₆ (norm_nonneg _) zero_le_one)
      have l₂ : ‖E*F'‖ ≤ D*ε*1 := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul k₆ hF (norm_nonneg _) ((norm_nonneg _).trans k₆))
      linarith
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [k₄]
    have k₉ := (norm_add_le (φ•(I*⁅F',B⁆)) (F*E-E*F')).trans (add_le_add k₇ k₈)
    refine (mul_le_mul k₉ (norm_constant (p e)) (norm_nonneg _) ((norm_nonneg _).trans k₉)).trans ?_
    have hD : 0 ≤ D := (Real.exp_pos _).le
    have l₁ : 0 ≤ D*‖W.q e‖*c e*‖p e‖*ε := by have := hc e; positivity
    have l₂ : 0 ≤ 2*D*‖p e‖*δ := by positivity
    simp only [T]
    linarith
  rw [h₁,sum_mul]
  exact norm_sum_le_of_le _ fun e _ => h₂ e

end StringAtlas
end Kpz.Yangian.Corrected
