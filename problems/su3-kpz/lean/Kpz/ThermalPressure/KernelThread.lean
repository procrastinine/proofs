import Kpz.ThermalPressure.KernelJoin

/-!
# Exchange of groups of rows

If a row can be exchanged with each of two others, it can be exchanged
with the two of them together. The registers are then exchanged one at a
time, so the norm of the exchange is at most the product of the norms.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.ThermalHierarchy Kpz.ThermalCurrent.Laurent Kpz.Yangian.Mixed
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure.Kernel

section Embeddings
variable {K A B C : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Matrices that act on different factors commute. -/
lemma embA_commute (e : K ≃ A × (B × C)) (f : K ≃ B × (A × C))
    (h : ∀ k, f k = ((e k).2.1,((e k).1,(e k).2.2))) (X : Mat A) (Y : Mat B) :
    Commute (embA e X) (embA f Y) := by
  have he (X : Mat A) : embA e X = (Matrix.reindexAlgEquiv ℂ ℂ e.symm) (X ⊗ₖ (1 : Mat (B × C))) := rfl
  have hf : embA f Y = (Matrix.reindexAlgEquiv ℂ ℂ e.symm) ((1 : Mat A) ⊗ₖ (Y ⊗ₖ (1 : Mat C))) := by
    ext i j
    rw [embA_apply,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,submatrix_apply,Equiv.symm_symm,
      kronecker_apply,kronecker_apply,Matrix.one_apply,Matrix.one_apply,h,h]
    by_cases h₁ : (e i).1 = (e j).1 <;> by_cases h₂ : (e i).2.2 = (e j).2.2 <;> simp [h₁,h₂]
  rw [he,hf,Commute,SemiconjBy,← map_mul,← map_mul,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]

lemma embA_complement (e : K ≃ A × B) (f : K ≃ B × A) (h : ∀ k, f k = (e k).swap)
    (X : Mat A) (Y : Mat B) : Commute (embA e X) (embA f Y) := by
  let e' : K ≃ A × (B × Unit) := e.trans ((Equiv.refl A).prodCongr (Equiv.prodPUnit B).symm)
  let f' : K ≃ B × (A × Unit) := f.trans ((Equiv.refl B).prodCongr (Equiv.prodPUnit A).symm)
  have he : embA e X = embA e' X := by
    ext i j
    simp only [embA_apply,e',Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,
      Equiv.refl_apply,(Equiv.prodPUnit B).symm.injective.eq_iff]
  have hf : embA f Y = embA f' Y := by
    ext i j
    simp only [embA_apply,f',Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,
      Equiv.refl_apply,(Equiv.prodPUnit A).symm.injective.eq_iff]
  rw [he,hf]
  refine embA_commute e' f' (fun k => ?_) X Y
  simp only [e',f',Equiv.trans_apply,h k]
  rfl

end Embeddings

section
variable {M : Type*} [Monoid M]

private lemma chain_right {m n u r s : M} (h : m*(u*r) = r*u*m) (g : n*(u*s) = s*u*n)
    (h' : Commute m s) (g' : Commute n r) : n*m*(u*(r*s)) = r*s*u*(n*m) := by
  calc
    _ = n*(m*(u*r))*s := by simp only [mul_assoc]
    _ = (n*r)*u*(m*s) := by rw [h]; simp only [mul_assoc]
    _ = r*(n*(u*s))*m := by rw [h'.eq,g'.eq]; simp only [mul_assoc]
    _ = _ := by rw [g]; simp only [mul_assoc]

private lemma chain_left {m n u v w : M} (h : m*(u*w) = w*u*m) (g : n*(v*w) = w*v*n)
    (h' : Commute m v) (g' : Commute n u) : m*n*(u*v*w) = w*(u*v)*(m*n) := by
  calc
    _ = m*(n*u)*(v*w) := by simp only [mul_assoc]
    _ = m*u*(n*(v*w)) := by rw [g'.eq]; simp only [mul_assoc]
    _ = (m*(u*w))*v*n := by rw [g]; simp only [mul_assoc]
    _ = w*u*(m*v)*n := by rw [h]; simp only [mul_assoc]
    _ = _ := by rw [h'.eq]; simp only [mul_assoc]

end

section Join
variable {d : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
  [Fintype δ] [DecidableEq δ]

/-- The first two of three registers, and the first with the third. -/
def outer (δ : Type) [Fintype δ] [DecidableEq δ] : PairM α γ →ₐ[ℂ] PairM α (γ × δ) :=
  embA (Equiv.prodAssoc α γ δ).symm

def inner (γ : Type) [Fintype γ] [DecidableEq γ] : PairM α δ →ₐ[ℂ] PairM α (γ × δ) :=
  embA (((Equiv.refl α).prodCongr (Equiv.prodComm γ δ)).trans (Equiv.prodAssoc α δ γ).symm)

/-- A row that passes two others separately passes both of them. -/
theorem swaps_append {M : PairM α γ} {N : PairM α δ} {U : Term α d} {R : Term γ d} {S : Term δ d}
    (h : Swaps M U R) (g : Swaps N U S) :
    Swaps (inner γ N * outer δ M) U (gA δ R * gB γ S) := by
  let K := (α × (γ × δ)) × Fin d
  let s₁ : Mat ((α × γ) × Fin d) →ₐ[ℂ] Mat K := embA
    { toFun := fun k => (((k.1.1,k.1.2.1),k.2),k.1.2.2)
      invFun := fun k => ((k.1.1.1,(k.1.1.2,k.2)),k.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let s₂ : Mat ((α × δ) × Fin d) →ₐ[ℂ] Mat K := embA
    { toFun := fun k => (((k.1.1,k.1.2.2),k.2),k.1.2.1)
      invFun := fun k => ((k.1.1.1,(k.2,k.1.1.2)),k.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e₁ : auxHom (α × (γ × δ)) (Fin d) (outer δ M) = s₁ (auxHom _ (Fin d) M) := by
    ext ⟨⟨a,b,c⟩,x⟩ ⟨⟨a',b',c'⟩,x'⟩
    simp only [s₁,outer,embA_apply,auxHom_apply,kronecker_apply,Matrix.one_apply,Equiv.coe_fn_mk,
      Equiv.prodAssoc_symm_apply]
    ring
  have e₂ : auxHom (α × (γ × δ)) (Fin d) (inner γ N) = s₂ (auxHom _ (Fin d) N) := by
    ext ⟨⟨a,b,c⟩,x⟩ ⟨⟨a',b',c'⟩,x'⟩
    simp only [s₂,inner,embA_apply,auxHom_apply,kronecker_apply,Matrix.one_apply,Equiv.coe_fn_mk,
      Equiv.prodAssoc_symm_apply,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,
      Equiv.refl_apply,Equiv.prodComm_apply,Prod.swap_prod_mk]
    ring
  have l₁ : Mixed.left α (γ × δ) (Fin d) U = s₁ (Mixed.left α γ (Fin d) U) := by
    rw [← eA1_left,← eA1_left]
    ext ⟨⟨a,b,c⟩,x⟩ ⟨⟨a',b',c'⟩,x'⟩
    simp only [s₁,embA_apply,eA1_apply,Equiv.coe_fn_mk,Prod.mk.injEq,ite_and]
    split_ifs <;> simp
  have l₂ : Mixed.left α (γ × δ) (Fin d) U = s₂ (Mixed.left α δ (Fin d) U) := by
    rw [← eA1_left,← eA1_left]
    ext ⟨⟨a,b,c⟩,x⟩ ⟨⟨a',b',c'⟩,x'⟩
    simp only [s₂,embA_apply,eA1_apply,Equiv.coe_fn_mk,Prod.mk.injEq,ite_and]
    split_ifs <;> simp
  have r₁ : Mixed.right α (γ × δ) (Fin d) (gA δ R) = s₁ (Mixed.right α γ (Fin d) R) := by
    rw [← eB1_right,← eB1_right]
    ext ⟨⟨a,b,c⟩,x⟩ ⟨⟨a',b',c'⟩,x'⟩
    simp only [s₁,embA_apply,eB1_apply,gA_apply,Equiv.coe_fn_mk]
    ring
  have r₂ : Mixed.right α (γ × δ) (Fin d) (gB γ S) = s₂ (Mixed.right α δ (Fin d) S) := by
    rw [← eB1_right,← eB1_right]
    ext ⟨⟨a,b,c⟩,x⟩ ⟨⟨a',b',c'⟩,x'⟩
    simp only [s₂,embA_apply,eB1_apply,gB_apply,Equiv.coe_fn_mk]
    ring
  have c₁ : Commute (s₁ (auxHom _ (Fin d) M)) (s₂ (Mixed.right α δ (Fin d) S)) := by
    let e : K ≃ (α × γ) × (δ × Fin d) :=
      { toFun := fun k => ((k.1.1,k.1.2.1),(k.1.2.2,k.2))
        invFun := fun k => ((k.1.1,(k.1.2,k.2.1)),k.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h₁ : s₁ (auxHom _ (Fin d) M) = embA e M := by
      ext ⟨⟨a,b,c⟩,x⟩ ⟨⟨a',b',c'⟩,x'⟩
      simp only [s₁,e,embA_apply,auxHom_apply,kronecker_apply,Matrix.one_apply,Equiv.coe_fn_mk,
        Prod.mk.injEq,ite_and]
      split_ifs <;> simp
    have h₂ : s₂ (Mixed.right α δ (Fin d) S) = embA (e.trans (Equiv.prodComm _ _)) S := by
      rw [← eB1_right]
      ext ⟨⟨a,b,c⟩,x⟩ ⟨⟨a',b',c'⟩,x'⟩
      simp only [s₂,e,embA_apply,eB1_apply,Equiv.coe_fn_mk,Equiv.trans_apply,Equiv.prodComm_apply,
        Prod.swap_prod_mk,Prod.mk.injEq,ite_and]
      split_ifs <;> simp
    rw [h₁,h₂]
    exact embA_complement _ _ (fun _ => rfl) _ _
  have c₂ : Commute (s₂ (auxHom _ (Fin d) N)) (s₁ (Mixed.right α γ (Fin d) R)) := by
    let e : K ≃ (α × δ) × (γ × Fin d) :=
      { toFun := fun k => ((k.1.1,k.1.2.2),(k.1.2.1,k.2))
        invFun := fun k => ((k.1.1,(k.2.1,k.1.2)),k.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h₁ : s₂ (auxHom _ (Fin d) N) = embA e N := by
      ext ⟨⟨a,b,c⟩,x⟩ ⟨⟨a',b',c'⟩,x'⟩
      simp only [s₂,e,embA_apply,auxHom_apply,kronecker_apply,Matrix.one_apply,Equiv.coe_fn_mk,
        Prod.mk.injEq,ite_and]
      split_ifs <;> simp
    have h₂ : s₁ (Mixed.right α γ (Fin d) R) = embA (e.trans (Equiv.prodComm _ _)) R := by
      rw [← eB1_right]
      ext ⟨⟨a,b,c⟩,x⟩ ⟨⟨a',b',c'⟩,x'⟩
      simp only [s₁,e,embA_apply,eB1_apply,Equiv.coe_fn_mk,Equiv.trans_apply,Equiv.prodComm_apply,
        Prod.swap_prod_mk,Prod.mk.injEq,ite_and]
      split_ifs <;> simp
    rw [h₁,h₂]
    exact embA_complement _ _ (fun _ => rfl) _ _
  have h' := congrArg s₁ (show auxHom _ (Fin d) M * (Mixed.left α γ (Fin d) U *
    Mixed.right α γ (Fin d) R) = _ from h)
  have g' := congrArg s₂ (show auxHom _ (Fin d) N * (Mixed.left α δ (Fin d) U *
    Mixed.right α δ (Fin d) S) = _ from g)
  simp only [map_mul] at h' g'
  change auxHom _ (Fin d) (inner γ N * outer δ M) * (Mixed.left α (γ × δ) (Fin d) U *
    Mixed.right α (γ × δ) (Fin d) (gA δ R * gB γ S)) = Mixed.right α (γ × δ) (Fin d)
      (gA δ R * gB γ S) * Mixed.left α (γ × δ) (Fin d) U * auxHom _ (Fin d) (inner γ N * outer δ M)
  rw [← l₂,l₁] at g'
  rw [map_mul,map_mul,e₁,e₂,l₁,r₁,r₂]
  exact chain_right h' g' c₁ c₂

/-- The first and the last of three registers, and the last two. -/
def around (δ : Type) [Fintype δ] [DecidableEq δ] : PairM α γ →ₐ[ℂ] PairM (α × δ) γ :=
  embA { toFun := fun k : (α × δ) × γ => ((k.1.1,k.2),k.1.2)
         invFun := fun k => ((k.1.1,k.2),k.1.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }

def lower (α : Type) [Fintype α] [DecidableEq α] : PairM δ γ →ₐ[ℂ] PairM (α × δ) γ :=
  embA { toFun := fun k : (α × δ) × γ => ((k.1.2,k.2),k.1.1)
         invFun := fun k => ((k.2,k.1.1),k.1.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }

/-- Two rows that pass a third one separately pass it together. -/
theorem swaps_prepend {M : PairM α γ} {N : PairM δ γ} {U : Term α d} {V : Term δ d} {W : Term γ d}
    (h : Swaps M U W) (g : Swaps N V W) :
    Swaps (around δ M * lower α N) (gA δ U * gB α V) W := by
  let K := ((α × δ) × γ) × Fin d
  let s₁ : Mat ((α × γ) × Fin d) →ₐ[ℂ] Mat K := embA
    { toFun := fun k => (((k.1.1.1,k.1.2),k.2),k.1.1.2)
      invFun := fun k => (((k.1.1.1,k.2),k.1.1.2),k.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let s₂ : Mat ((δ × γ) × Fin d) →ₐ[ℂ] Mat K := embA
    { toFun := fun k => (((k.1.1.2,k.1.2),k.2),k.1.1.1)
      invFun := fun k => (((k.2,k.1.1.1),k.1.1.2),k.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e₁ : auxHom ((α × δ) × γ) (Fin d) (around δ M) = s₁ (auxHom _ (Fin d) M) := by
    ext ⟨⟨⟨a,c⟩,b⟩,x⟩ ⟨⟨⟨a',c'⟩,b'⟩,x'⟩
    simp only [s₁,around,embA_apply,auxHom_apply,kronecker_apply,Matrix.one_apply,Equiv.coe_fn_mk]
    ring
  have e₂ : auxHom ((α × δ) × γ) (Fin d) (lower α N) = s₂ (auxHom _ (Fin d) N) := by
    ext ⟨⟨⟨a,c⟩,b⟩,x⟩ ⟨⟨⟨a',c'⟩,b'⟩,x'⟩
    simp only [s₂,lower,embA_apply,auxHom_apply,kronecker_apply,Matrix.one_apply,Equiv.coe_fn_mk]
    ring
  have l₁ : Mixed.left (α × δ) γ (Fin d) (gA δ U) = s₁ (Mixed.left α γ (Fin d) U) := by
    rw [← eA1_left,← eA1_left]
    ext ⟨⟨⟨a,c⟩,b⟩,x⟩ ⟨⟨⟨a',c'⟩,b'⟩,x'⟩
    simp only [s₁,embA_apply,eA1_apply,gA_apply,Equiv.coe_fn_mk]
    ring
  have l₂ : Mixed.left (α × δ) γ (Fin d) (gB α V) = s₂ (Mixed.left δ γ (Fin d) V) := by
    rw [← eA1_left,← eA1_left]
    ext ⟨⟨⟨a,c⟩,b⟩,x⟩ ⟨⟨⟨a',c'⟩,b'⟩,x'⟩
    simp only [s₂,embA_apply,eA1_apply,gB_apply,Equiv.coe_fn_mk]
    ring
  have r₁ : Mixed.right (α × δ) γ (Fin d) W = s₁ (Mixed.right α γ (Fin d) W) := by
    rw [← eB1_right,← eB1_right]
    ext ⟨⟨⟨a,c⟩,b⟩,x⟩ ⟨⟨⟨a',c'⟩,b'⟩,x'⟩
    simp only [s₁,embA_apply,eB1_apply,Equiv.coe_fn_mk,Prod.mk.injEq,ite_and]
    split_ifs <;> simp
  have r₂ : Mixed.right (α × δ) γ (Fin d) W = s₂ (Mixed.right δ γ (Fin d) W) := by
    rw [← eB1_right,← eB1_right]
    ext ⟨⟨⟨a,c⟩,b⟩,x⟩ ⟨⟨⟨a',c'⟩,b'⟩,x'⟩
    simp only [s₂,embA_apply,eB1_apply,Equiv.coe_fn_mk,Prod.mk.injEq,ite_and]
    split_ifs <;> simp
  have c₁ : Commute (s₁ (auxHom _ (Fin d) M)) (s₂ (Mixed.left δ γ (Fin d) V)) := by
    let e : K ≃ (α × γ) × (δ × Fin d) :=
      { toFun := fun k => ((k.1.1.1,k.1.2),(k.1.1.2,k.2))
        invFun := fun k => (((k.1.1,k.2.1),k.1.2),k.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h₁ : s₁ (auxHom _ (Fin d) M) = embA e M := by
      ext ⟨⟨⟨a,c⟩,b⟩,x⟩ ⟨⟨⟨a',c'⟩,b'⟩,x'⟩
      simp only [s₁,e,embA_apply,auxHom_apply,kronecker_apply,Matrix.one_apply,Equiv.coe_fn_mk,
        Prod.mk.injEq,ite_and]
      split_ifs <;> simp
    have h₂ : s₂ (Mixed.left δ γ (Fin d) V) = embA (e.trans (Equiv.prodComm _ _)) V := by
      rw [← eA1_left]
      ext ⟨⟨⟨a,c⟩,b⟩,x⟩ ⟨⟨⟨a',c'⟩,b'⟩,x'⟩
      simp only [s₂,e,embA_apply,eA1_apply,Equiv.coe_fn_mk,Equiv.trans_apply,Equiv.prodComm_apply,
        Prod.swap_prod_mk,Prod.mk.injEq,ite_and]
      split_ifs <;> simp
    rw [h₁,h₂]
    exact embA_complement _ _ (fun _ => rfl) _ _
  have c₂ : Commute (s₂ (auxHom _ (Fin d) N)) (s₁ (Mixed.left α γ (Fin d) U)) := by
    let e : K ≃ (δ × γ) × (α × Fin d) :=
      { toFun := fun k => ((k.1.1.2,k.1.2),(k.1.1.1,k.2))
        invFun := fun k => (((k.2.1,k.1.1),k.1.2),k.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h₁ : s₂ (auxHom _ (Fin d) N) = embA e N := by
      ext ⟨⟨⟨a,c⟩,b⟩,x⟩ ⟨⟨⟨a',c'⟩,b'⟩,x'⟩
      simp only [s₂,e,embA_apply,auxHom_apply,kronecker_apply,Matrix.one_apply,Equiv.coe_fn_mk,
        Prod.mk.injEq,ite_and]
      split_ifs <;> simp
    have h₂ : s₁ (Mixed.left α γ (Fin d) U) = embA (e.trans (Equiv.prodComm _ _)) U := by
      rw [← eA1_left]
      ext ⟨⟨⟨a,c⟩,b⟩,x⟩ ⟨⟨⟨a',c'⟩,b'⟩,x'⟩
      simp only [s₁,e,embA_apply,eA1_apply,Equiv.coe_fn_mk,Equiv.trans_apply,Equiv.prodComm_apply,
        Prod.swap_prod_mk,Prod.mk.injEq,ite_and]
      split_ifs <;> simp
    rw [h₁,h₂]
    exact embA_complement _ _ (fun _ => rfl) _ _
  have h' := congrArg s₁ (show auxHom _ (Fin d) M * (Mixed.left α γ (Fin d) U *
    Mixed.right α γ (Fin d) W) = _ from h)
  have g' := congrArg s₂ (show auxHom _ (Fin d) N * (Mixed.left δ γ (Fin d) V *
    Mixed.right δ γ (Fin d) W) = _ from g)
  simp only [map_mul] at h' g'
  change auxHom _ (Fin d) (around δ M * lower α N) * (Mixed.left (α × δ) γ (Fin d)
    (gA δ U * gB α V) * Mixed.right (α × δ) γ (Fin d) W) = Mixed.right (α × δ) γ (Fin d) W *
      Mixed.left (α × δ) γ (Fin d) (gA δ U * gB α V) * auxHom _ (Fin d) (around δ M * lower α N)
  rw [← r₂,r₁] at g'
  rw [map_mul,map_mul,e₁,e₂,l₁,l₂,r₁]
  exact chain_left h' g' c₁ c₂

end Join

end Kpz.ThermalPressure.Kernel
