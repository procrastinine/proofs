import Kpz.YangianCorrected.WindowChart
import Kpz.YangianCorrected.RotorSpin

/-!
# Ordered products of a rotor over a string

A rotor acts on each site of a string with the shift given by the rapidity of
the site. The product of two rotors on different registers acts as the product
of the two actions.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

section Rectangle
variable {α γ ω ν μ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
  [Fintype ω] [DecidableEq ω] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

/-- An embedding of the registers applied to a map between two windows. -/
def extendRect (φ : Emb α γ) (E : Matrix (α × ω) (α × ν) ℂ) : Matrix (γ × ω) (γ × ν) ℂ :=
  Matrix.of fun p q => φ (Matrix.of fun a b => E (a,p.2) (b,q.2)) p.1 q.1

variable (φ : Emb α γ)

theorem extendRect_mul (E : Matrix (α × ω) (α × ν) ℂ) (F : Matrix (α × ν) (α × μ) ℂ) :
    extendRect φ (E*F) = extendRect φ E*extendRect φ F := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have h : (Matrix.of fun a b => (E*F) (a,x) (b,y)) =
      ∑ k, (Matrix.of fun a b => E (a,x) (b,k))*Matrix.of fun a b => F (a,k) (b,y) := by
    ext a b
    rw [Matrix.sum_apply,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  change φ (Matrix.of fun a b => (E*F) (a,x) (b,y)) a b = _
  rw [h,map_sum,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul,Matrix.mul_apply]
  rfl

theorem extendRect_conj (E : Matrix (α × ω) (α × ν) ℂ) : (extendRect φ E)ᴴ = extendRect φ Eᴴ := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have h := congrFun (congrFun (map_star φ (Matrix.of fun a b => E (a,y) (b,x))) a) b
  exact h.symm

theorem extendRect_sub (E F : Matrix (α × ω) (α × ν) ℂ) :
    extendRect φ (E-F) = extendRect φ E-extendRect φ F := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (map_sub φ (Matrix.of fun a b => E (a,x) (b,y)) (Matrix.of fun a b => F (a,x) (b,y))) a) b

theorem extendRect_smul (c : ℂ) (E : Matrix (α × ω) (α × ν) ℂ) :
    extendRect φ (c•E) = c•extendRect φ E := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (map_smul φ c (Matrix.of fun a b => E (a,x) (b,y))) a) b

theorem extendRect_const (q : Matrix ω ν ℂ) :
    extendRect φ ((1 : Mat α) ⊗ₖ q) = (1 : Mat γ) ⊗ₖ q := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have h : (Matrix.of fun a b => ((1 : Mat α) ⊗ₖ q) (a,x) (b,y)) = q x y•(1 : Mat α) := by
    ext a b
    simp [kronecker_apply,mul_comm]
  change φ (Matrix.of fun a b => ((1 : Mat α) ⊗ₖ q) (a,x) (b,y)) a b = _
  rw [h,map_smul,map_one]
  simp [kronecker_apply,mul_comm]

theorem extendRect_square (E : PairM α ω) : extendRect φ E = extendStar ω φ E := rfl

theorem extendRect_norm (E : Matrix (α × ω) (α × ν) ℂ) : ‖extendRect φ E‖ ≤ ‖E‖ := by
  have h : ‖extendRect φ E‖*‖extendRect φ E‖ ≤ ‖E‖*‖E‖ := by
    have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self (extendRect φ E)ᴴ
    have h₂ := Matrix.l2_opNorm_conjTranspose_mul_self Eᴴ
    rw [conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] at h₁ h₂
    rw [← h₁,← h₂,extendRect_conj,← extendRect_mul,extendRect_square]
    exact Rotor.lift_norm ω φ _
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr h

end Rectangle

namespace Strings
variable {κ : Type}

/-- The product of two families over a string, if different sites commute. -/
theorem along_mul {R : Type*} [Monoid R] {f g : κ → ℂ → R}
    (h : ∀ i j u v, i ≠ j → Commute (g i u) (f j v)) {l : Sites κ} (hl : (l.map Prod.fst).Nodup) :
    along (fun i u => f i u*g i u) l = along f l*along g l := by
  have hc (l : Sites κ) (x : R) (F : κ → ℂ → R) (h : ∀ a ∈ l, Commute x (F a.1 a.2.2)) : Commute x (along F l) := by
    induction l with
    | nil => exact Commute.one_right x
    | cons a l ih =>
      obtain ⟨i,b,u⟩ := a
      have h₁ := h (i,b,u) List.mem_cons_self
      have h₂ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
      cases b
      · exact h₂.mul_right h₁
      · exact h₁.mul_right h₂
  induction l with
  | nil => exact (one_mul 1).symm
  | cons a l ih =>
    obtain ⟨i,b,u⟩ := a
    rw [List.map_cons,List.nodup_cons] at hl
    have ho : ∀ a ∈ l, i ≠ a.1 := fun a ha h => hl.1 (List.mem_map.mpr ⟨a,ha,h.symm⟩)
    have h₁ : Commute (g i u) (along f l) := hc l _ f fun a ha => h i a.1 u a.2.2 (ho a ha)
    have h₂ : Commute (along g l) (f i u) := (hc l _ g fun a ha => (h a.1 i a.2.2 u (Ne.symm (ho a ha))).symm).symm
    cases b
    · change along (fun i u => f i u*g i u) l*(f i u*g i u) = (along f l*f i u)*(along g l*g i u)
      rw [ih hl.2,mul_assoc,← mul_assoc (along g l),h₂.eq]
      simp only [mul_assoc]
    · change (f i u*g i u)*along (fun i u => f i u*g i u) l = (f i u*along f l)*(g i u*along g l)
      rw [ih hl.2,mul_assoc,← mul_assoc (g i u),h₁.eq]
      simp only [mul_assoc]

end Strings

namespace Rotor
variable {α γ κ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ]
  {K δ δ' : ℝ}

/-- An operator on the registers and one site, as a sum of products. -/
theorem amplify_flatten {ν : Type} [Fintype ν] [DecidableEq ν] (ψ : Mat (Fin 2) →⋆ₐ[ℂ] Mat ν) (X : Block (Mat α)) :
    amplify α ψ (flatten X) = ∑ i, ∑ k, X i k ⊗ₖ ψ (Matrix.single i k 1) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have h : (Matrix.of fun i k => X i k a b) = ∑ i, ∑ k, X i k a b•Matrix.single i k (1:ℂ) := by
    ext m n
    fin_cases m <;> fin_cases n <;> simp [Matrix.single_apply,Fin.sum_univ_two]
  change ψ (Matrix.of fun i k => X i k a b) x y = _
  rw [h]
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply]

theorem site_commute {i j : κ} (h : i ≠ j) {X Y : Block (Mat α)} (hc : ∀ a b c d, Commute (X a b) (Y c d)) :
    Commute (amplify α (Strings.place i) (flatten X)) (amplify α (Strings.place j) (flatten Y)) := by
  rw [amplify_flatten,amplify_flatten]
  refine Commute.sum_right _ _ _ fun c _ => Commute.sum_right _ _ _ fun d _ =>
    Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ => ?_
  change _*_ = _*_
  rw [← mul_kronecker_mul,← mul_kronecker_mul,(hc a b c d).eq,(block_commute h _ _).eq]

/-- The rotor on the sites of a string, with the shifts given by the rapidities. -/
def ribbon (G : Rotor α K δ) (l : Sites κ) : PairM α (κ → Fin 2) :=
  along (fun i u => amplify α (Strings.place i) (flatten (G.at' (Complex.I*u/2)))) l

theorem ribbon_lift (G : Rotor α K δ) (φ : Emb α γ) (l : Sites κ) :
    (G.lift φ).ribbon l = extendRect φ (G.ribbon l) := by
  rw [extendRect_square,ribbon,ribbon]
  have h := map_along (extendStar (κ → Fin 2) φ).toAlgHom.toMonoidHom
    (fun (i : κ) (u : ℂ) => amplify α (Strings.place i) (flatten (G.at' (Complex.I*u/2)))) l
  refine Eq.trans ?_ h.symm
  congr 1
  funext i u
  rw [G.lift_at]
  change amplify γ (Strings.place i) (flatten ((G.at' (Complex.I*u/2)).map φ)) =
    extendStar (κ → Fin 2) φ (amplify α (Strings.place i) (flatten (G.at' (Complex.I*u/2))))
  rw [amplify_flatten,amplify_flatten,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hk (X : Mat α) (Y : Mat (κ → Fin 2)) : X ⊗ₖ Y = auxHom α _ X*siteHom α _ Y := by
    rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have hk' (X : Mat γ) (Y : Mat (κ → Fin 2)) : X ⊗ₖ Y = auxHom γ _ X*siteHom γ _ Y := by
    rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [hk,map_mul,Laurent.extendStar_aux,Laurent.extendStar_site,hk']
  rfl

theorem ribbon_mul [Nonempty α] (G : Rotor α K δ) (H : Rotor α K δ') (h : G.Apart H) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    {l : Sites κ} (hl : (l.map Prod.fst).Nodup) : (G.mul H h hδ hδ').ribbon l = G.ribbon l*H.ribbon l := by
  have hc (v w : ℂ) (i j k l : Fin 2) : Commute (G.at' v i j) (H.at' w k l) :=
    value_commute h v w i j k l
  have hm : (G.mul H h hδ hδ').ribbon l = along (fun i u =>
      amplify α (Strings.place i) (flatten (G.at' (Complex.I*u/2)))*
        amplify α (Strings.place i) (flatten (H.at' (Complex.I*u/2)))) l := by
    rw [ribbon]
    congr 1
    funext i u
    rw [← map_mul,← map_mul]
    congr 2
    exact value_multiply _ _ _ _ _
  rw [hm]
  exact along_mul (fun i j u v hij => site_commute hij fun a b c d => (hc _ _ c d a b).symm) hl

/-- The sum of the shifts of a string. -/
def weight (l : Sites κ) : ℝ := (l.map fun a => ‖Complex.I*a.2.2/2‖).sum

theorem ribbon_norm [Nonempty α] (G : Rotor α K δ) (hδ : 0 ≤ δ) (l : Sites κ) :
    ‖G.ribbon l‖ ≤ Real.exp (δ*weight l) := by
  have h₁ (i : κ) (u : ℂ) : ‖amplify α (Strings.place i) (flatten (G.at' (Complex.I*u/2)))‖ ≤
      Real.exp (δ*‖Complex.I*u/2‖) :=
    (NonUnitalStarAlgHom.norm_apply_le (amplify α (Strings.place i)) _).trans (G.at_norm hδ _)
  rw [ribbon]
  induction l with
  | nil =>
    have : ‖(1 : PairM α (κ → Fin 2))‖ = 1 := norm_one
    simp [along,weight]
  | cons a l ih =>
    obtain ⟨i,b,u⟩ := a
    have hw : weight ((i,b,u)::l) = ‖Complex.I*u/2‖+weight l := by rw [weight,weight,List.map_cons,List.sum_cons]
    rw [hw,mul_add,Real.exp_add]
    cases b
    · exact (norm_mul_le _ _).trans ((mul_comm _ _).trans_le
        (mul_le_mul (h₁ i u) ih (norm_nonneg _) (Real.exp_nonneg _)))
    · exact (norm_mul_le _ _).trans (mul_le_mul (h₁ i u) ih (norm_nonneg _) (Real.exp_nonneg _))

end Rotor
end Kpz.Yangian.Corrected
