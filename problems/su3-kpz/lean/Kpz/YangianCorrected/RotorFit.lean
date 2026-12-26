import Kpz.YangianCorrected.RotorRibbon

/-!
# Window matrices that follow a rotor

A window is covered by strings of doublets. A matrix on some registers and the
window follows a rotor if, on each of the strings, it is a number close to one
times the ordered product of the rotor, up to a small error. This property is
preserved when the matrices of different registers are multiplied.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Maps between windows, extended to a register, are bounded uniformly in the register. -/
theorem norm_constant {σ ω ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ω] [DecidableEq ω] [Fintype ν]
    [DecidableEq ν] (q : Matrix ω ν ℂ) : ‖(1 : Mat σ) ⊗ₖ q‖ ≤ ‖q‖ := by
  have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self ((1 : Mat σ) ⊗ₖ q)ᴴ
  have h₂ := Matrix.l2_opNorm_conjTranspose_mul_self qᴴ
  rw [conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] at h₁ h₂
  have h₃ : ((1 : Mat σ) ⊗ₖ q)*((1 : Mat σ) ⊗ₖ q)ᴴ = Laurent.siteStar σ ω (q*qᴴ) := by
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
    rfl
  rw [h₃] at h₁
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr ?_
  rw [← h₁,← h₂]
  exact NonUnitalStarAlgHom.norm_apply_le (Laurent.siteStar σ ω) _

variable {ω : Type} [Fintype ω] [DecidableEq ω]

/-- An atlas of a window whose charts are strings of doublets. -/
structure StringAtlas (S J : Triple (Mat ω)) where
  atlas : Spin.Atlas S
  sites : ∀ e, Sites (atlas.chart e).κ
  nodup : ∀ e, ((sites e).map Prod.fst).Nodup
  full : ∀ e i, i ∈ (sites e).map Prod.fst
  spin : ∀ e a, S a*(atlas.chart e).q = (atlas.chart e).q*spins (sites e) a
  level : ∀ e a, J a*(atlas.chart e).q = (atlas.chart e).q*levels (sites e) a

theorem nonempty_stringAtlas {S J : Triple (Mat ω)} (h : Level S J) (hc : Compact S J) :
    Nonempty (StringAtlas S J) := by
  obtain ⟨A,hA⟩ := exists_atlas h hc
  choose l h₁ h₂ h₃ h₄ using hA
  exact ⟨⟨A,l,h₁,h₂,h₃,h₄⟩⟩

namespace StringAtlas
variable {S J : Triple (Mat ω)} (W : StringAtlas S J)

/-- The map of a chart. -/
def q (e : W.atlas.E) : Matrix ω ((W.atlas.chart e).κ → Fin 2) ℂ := (W.atlas.chart e).q

/-- A bound for the shifts of all charts. -/
def weight : ℝ := ∑ e, Rotor.weight (W.sites e)

theorem weight_nonneg (e : W.atlas.E) : 0 ≤ Rotor.weight (W.sites e) :=
  List.sum_nonneg fun x hx => by
    obtain ⟨a,-,rfl⟩ := List.mem_map.mp hx
    exact norm_nonneg _

theorem weight_le (e : W.atlas.E) : Rotor.weight (W.sites e) ≤ W.weight :=
  Finset.single_le_sum (f:=fun e => Rotor.weight (W.sites e)) (fun e _ => W.weight_nonneg e) (mem_univ e)

theorem weight_total : 0 ≤ W.weight := Finset.sum_nonneg fun e _ => W.weight_nonneg e

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
  {K δ δ' ε ε' C : ℝ}

/-- A matrix on the registers and the window that follows the rotor on each chart. -/
structure Follows (G : Rotor α K δ) (C ε : ℝ) (M : PairM α ω) : Prop where
  bounded : ‖M‖ ≤ 1
  chart : ∀ e, ∃ φ : ℂ, ‖φ-1‖ ≤ Real.exp (C*δ)-1 ∧
    ‖M*((1 : Mat α) ⊗ₖ W.q e)-φ•(((1 : Mat α) ⊗ₖ W.q e)*G.ribbon (W.sites e))‖ ≤
      Real.exp ((C+W.weight)*δ)*ε

variable {W}

/-- The matrix of a group of registers in a larger algebra. -/
theorem Follows.lift {G : Rotor α K δ} {M : PairM α ω} (h : W.Follows G C ε M) (f : Laurent.Emb α β) :
    W.Follows (G.lift f) C ε (extendRect f M) := by
  refine ⟨(extendRect_norm f M).trans h.bounded,fun e => ?_⟩
  obtain ⟨φ,h₁,h₂⟩ := h.chart e
  refine ⟨φ,h₁,le_trans (le_of_eq ?_) ((extendRect_norm f _).trans h₂)⟩
  rw [extendRect_sub,extendRect_smul,extendRect_mul,extendRect_mul,extendRect_const,Rotor.ribbon_lift]

/-- A small change of the matrix. -/
theorem Follows.near {G : Rotor α K δ} {M N : PairM α ω} (h : W.Follows G C ε M) (hN : ‖N‖ ≤ 1) {κ : ℝ} (hn : ‖N-M‖ ≤ κ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) : W.Follows G C (ε+κ*∑ e, ‖W.q e‖) N := by
  refine ⟨hN,fun e => ?_⟩
  obtain ⟨φ,h₁,h₂⟩ := h.chart e
  refine ⟨φ,h₁,?_⟩
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hn
  have h₃ : N*((1 : Mat α) ⊗ₖ W.q e)-φ•(((1 : Mat α) ⊗ₖ W.q e)*G.ribbon (W.sites e)) =
      (M*((1 : Mat α) ⊗ₖ W.q e)-φ•(((1 : Mat α) ⊗ₖ W.q e)*G.ribbon (W.sites e)))+(N-M)*((1 : Mat α) ⊗ₖ W.q e) := by
    rw [Matrix.sub_mul]
    abel
  have h₄ : ‖(1 : Mat α) ⊗ₖ W.q e‖ ≤ ∑ e, ‖W.q e‖ :=
    (norm_constant (W.q e)).trans (Finset.single_le_sum (f:=fun e => ‖W.q e‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ e))
  have h₅ : 1 ≤ Real.exp ((C+W.weight)*δ) := Real.one_le_exp (mul_nonneg (add_nonneg hC W.weight_total) hδ)
  have h₆ : 0 ≤ κ*∑ e, ‖W.q e‖ := mul_nonneg hκ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [h₃,mul_add]
  refine (norm_add_le _ _).trans (add_le_add h₂ ((Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hn h₄ (norm_nonneg _) hκ).trans (le_mul_of_one_le_left h₆ h₅))))

/-- The matrices of two groups of registers with commuting entries, one after the other. -/
theorem Follows.mul {G : Rotor α K δ} {H : Rotor α K δ'} {M N : PairM α ω}
    (h : W.Follows G C ε M) (h' : W.Follows H C ε' N) (ha : G.Apart H) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : W.Follows (G.mul H ha hδ hδ') C (ε+ε') (M*N) := by
  have hM := h.bounded
  have hw := W.weight_total
  refine ⟨(norm_mul_le _ _).trans (mul_le_one₀ hM (norm_nonneg _) h'.bounded),fun e => ?_⟩
  obtain ⟨φ,h₁,h₂⟩ := h.chart e
  obtain ⟨ψ,h₃,h₄⟩ := h'.chart e
  have hψ : ‖ψ‖ ≤ Real.exp (C*δ') := by
    have := norm_le_norm_sub_add ψ 1
    rw [norm_one] at this
    linarith
  refine ⟨φ*ψ,?_,?_⟩
  · have he : φ*ψ-1 = (φ-1)*ψ+(ψ-1) := by ring
    rw [he,mul_add,Real.exp_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h₅ : 0 ≤ Real.exp (C*δ)-1 := (norm_nonneg _).trans h₁
    have := mul_le_mul h₁ hψ (norm_nonneg _) h₅
    linarith
  · let R := G.ribbon (W.sites e)
    let T := H.ribbon (W.sites e)
    let I := (1 : Mat α) ⊗ₖ W.q e
    have hr : (G.mul H ha hδ hδ').ribbon (W.sites e) = R*T := Rotor.ribbon_mul _ _ ha hδ hδ' (W.nodup e)
    let E := M*I-φ•(I*R)
    let F := N*I-ψ•(I*T)
    have hE : M*I = φ•(I*R)+E := (add_sub_cancel _ _).symm
    have hF : N*I = ψ•(I*T)+F := (add_sub_cancel _ _).symm
    have hd : M*N*I-(φ*ψ)•(I*(R*T)) = ψ•(E*T)+M*F := by
      rw [Matrix.mul_assoc,hF,Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,hE,Matrix.add_mul,
        Matrix.smul_mul,Matrix.mul_assoc I,smul_add,smul_smul,mul_comm ψ φ]
      abel
    have hT : ‖T‖ ≤ Real.exp (W.weight*δ') := by
      refine (H.ribbon_norm hδ' _).trans (Real.exp_le_exp.mpr ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (W.weight_le e) hδ'
    rw [hr]
    change ‖M*N*I-(φ*ψ)•(I*(R*T))‖ ≤ _
    rw [hd]
    have e₁ : ‖ψ•(E*T)‖ ≤ Real.exp ((C+W.weight)*(δ+δ'))*ε := by
      rw [norm_smul]
      calc _ ≤ Real.exp (C*δ')*((Real.exp ((C+W.weight)*δ)*ε)*Real.exp (W.weight*δ')) := by
            refine mul_le_mul hψ ((Matrix.l2_opNorm_mul _ _).trans ?_) (norm_nonneg _) (Real.exp_nonneg _)
            exact mul_le_mul h₂ hT (norm_nonneg _) (by positivity)
        _ = _ := by
            rw [show (C+W.weight)*(δ+δ') = C*δ'+((C+W.weight)*δ+W.weight*δ') by ring,Real.exp_add,Real.exp_add]
            ring
    have e₂ : ‖M*F‖ ≤ Real.exp ((C+W.weight)*(δ+δ'))*ε' := by
      refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hM).trans (h₄.trans ?_))
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hε'
      nlinarith [mul_nonneg (add_nonneg hC hw) hδ]
    refine (norm_add_le _ _).trans ((add_le_add e₁ e₂).trans_eq ?_)
    ring

/-- The matrices of two groups of registers on a product of two spaces. -/
theorem Follows.combine {G : Rotor α K δ} {H : Rotor β K δ'} {M : PairM α ω} {N : PairM β ω}
    (h : W.Follows G C ε M) (h' : W.Follows H C ε' N) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : W.Follows (G.combine H hδ hδ') C (ε+ε')
      (extendRect (Laurent.auxStar α β) M*extendRect (Laurent.siteStar α β) N) :=
  (h.lift (Laurent.auxStar α β)).mul (h'.lift (Laurent.siteStar α β)) (fun _ _ _ _ _ _ => aux_site_comm _ _) hC hδ hδ' hε hε'

end StringAtlas
end Kpz.Yangian.Corrected
