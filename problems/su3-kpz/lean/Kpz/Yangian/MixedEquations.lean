import Kpz.Yangian.MixedCenters
import Kpz.Yangian.MixedInfinitesimal

/-!
# The two exchange equations

The unknown matrix commutes with the sum of the auxiliary spins. The
second equation exchanges the adjoints of the two ordered products.
Both linear systems have degree at most two in the inverse separation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

variable {N : ℕ} {G : LieAlg N} {V : Rep G γ}

def exchange (M : Mat α) : Mat α →ₗ[ℂ] Mat α →ₗ[ℂ] Mat α :=
  LinearMap.mk₂ ℂ (fun A B => M * (A * B) - B * A * M)
    (by intros; simp only [add_mul,mul_add]; abel)
    (by intros; simp only [smul_mul_assoc,mul_smul_comm,smul_sub])
    (by intros; simp only [add_mul,mul_add]; abel)
    (by intros; simp only [smul_mul_assoc,mul_smul_comm,smul_sub])

def forward : Mat α →ₗ[ℂ] Mat α →ₗ[ℂ] Mat α →ₗ[ℂ] Mat α where
  toFun := exchange
  map_add' X Y := by
    ext A B : 2
    change (X+Y) * (A*B) - B*A*(X+Y) = (X*(A*B)-B*A*X) + (Y*(A*B)-B*A*Y)
    rw [add_mul,mul_add,add_sub_add_comm]
  map_smul' c X := by
    ext A B : 2
    change (c • X) * (A*B) - B*A*(c • X) = c • (X*(A*B)-B*A*X)
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]

def reverse : Mat α →ₗ[ℂ] Mat α →ₗ[ℂ] Mat α →ₗ[ℂ] Mat α where
  toFun X := (forward X).flip
  map_add' X Y := by rw [map_add]; rfl
  map_smul' c X := by rw [map_smul]; rfl

lemma exchange_apply (M X Y : Mat α) : exchange M X Y = M * (X*Y) - Y*X*M := rfl

lemma forward_apply (M X Y : Mat α) : forward M X Y = M * (X*Y) - Y*X*M := rfl

lemma reverse_apply (M X Y : Mat α) : reverse M X Y = M * (Y*X) - X*Y*M := rfl

lemma forward_one (M : Mat α) : forward M 1 1 = 0 := by
  rw [forward_apply,one_mul,mul_one,one_mul,sub_self]

lemma reverse_one (M : Mat α) : reverse M 1 1 = 0 := by
  rw [reverse_apply,one_mul,mul_one,one_mul,sub_self]

lemma forward_top (M X Y : Mat α) (h : Commute M (X+Y)) :
    forward M X 1 + forward M 1 Y = 0 := by
  have hh := ad_eq_zero h.eq
  rw [map_add] at hh
  simpa only [forward_apply,ad_apply,mul_one,one_mul] using hh

lemma reverse_top (M X Y : Mat α) (h : Commute M (X+Y)) :
    reverse M X 1 + reverse M 1 Y = 0 := by
  simpa only [forward_apply,reverse_apply,mul_one,one_mul] using forward_top M X Y h

namespace Row

variable (A : Row V α) (B : Row V β)

abbrev Joint := Subalgebra.centralizer ℂ (Set.range (A.T₂ B))

lemma mem_joint {X : PairM α β} : X ∈ A.Joint B ↔ ∀ a, Commute X (A.T₂ B a) := by
  rw [Subalgebra.mem_centralizer_iff]
  exact ⟨fun h a => (h _ ⟨a,rfl⟩).symm,fun h _ ⟨a,e⟩ => e ▸ (h a).symm.eq⟩

lemma fixed (X : A.Joint B) (a : Fin N) : Commute X.val (A.T₂ B a) :=
  (A.mem_joint B).mp X.property a

def adj (X : A.Joint B) : A.Joint B :=
  ⟨X.valᴴ,(A.mem_joint B).mpr fun a => by
    have e : Commute X.valᴴ (A.T₂ B a)ᴴ := (A.fixed B X a).star_star
    rwa [T₂_herm] at e⟩

lemma dual_balance (X : A.Joint B) :
    Commute (firstTwo α β γ X.val) (A.linAᴴ + B.linBᴴ) := by
  have he := A.balance B (A.fixed B (A.adj B X))
  have h : Commute (firstTwo α β γ X.valᴴ)ᴴ (A.linA+B.linB)ᴴ := he.star_star
  rwa [conjTranspose_auxHom,conjTranspose_conjTranspose,conjTranspose_add] at h

abbrev M (X : A.Joint B) := firstTwo α β γ X.val

def hom : A.Joint B →ₗ[ℂ] PairM (α × β) γ :=
  (firstTwo α β γ).toLinearMap.comp (A.Joint B).val.toLinearMap

abbrev Record (α β γ : Type) := Coeff (PairM (α × β) γ) × Coeff (PairM (α × β) γ)

def system (t : ℝ) : A.Joint B →ₗ[ℂ] Record α β γ :=
  ((Coeff.equations (A.first 0) A.linA (B.second 0) B.linB forward t).prod
    (Coeff.equations (A.first 0)ᴴ A.linAᴴ (B.second 0)ᴴ B.linBᴴ reverse t)).comp (A.hom B)

lemma quadratic : QuadraticFamily (A.system B) :=
  ((Coeff.polynomial _ _ _ _ forward).prod
    (Coeff.polynomial _ _ _ _ reverse)).precomp (A.hom B)

lemma eval_left (x : ℝ) :
    Coeff.evaluate (A.first (β:=β) 0) A.linA x = A.first x := (A.first_expansion x).symm

lemma eval_right (x : ℝ) :
    Coeff.evaluate (B.second (α:=α) 0) B.linB x = B.second x := (B.second_expansion x).symm

omit [Fintype α] in
lemma eval_adj (X P : Mat α) (x : ℝ) :
    Coeff.evaluate Xᴴ Pᴴ x = (Coeff.evaluate X P x)ᴴ := by
  simp only [Coeff.evaluate,conjTranspose_add,conjTranspose_smul,star_pow,
    Complex.star_def,Complex.conj_ofReal,conjTranspose_one]

omit [Fintype α] in
lemma far_adj (X P : Mat α) (t x : ℝ) :
    Coeff.far Xᴴ Pᴴ t x = (Coeff.far X P t x)ᴴ := by
  simp only [Coeff.far,conjTranspose_add,conjTranspose_smul,star_pow,star_mul',
    Complex.star_def,Complex.conj_ofReal,conjTranspose_one,eval_adj,map_ofNat]

abbrev farA (t x : ℝ) := Coeff.far (A.first (β:=β) 0) A.linA (-t) x
abbrev farB (t x : ℝ) := Coeff.far (B.second (α:=α) 0) B.linB t x

lemma value_A (X : A.Joint B) (t x : ℝ) :
    Coeff.atA t x ((A.system B t) X).1 =
    A.M B X * (A.first x * B.farB t x) - B.farB t x * A.first x * A.M B X := by
  have he := Coeff.formula_A (A.first 0) A.linA (B.second 0) B.linB (forward (A.M B X))
    (forward_one _) (forward_top _ _ _ (A.balance B (A.fixed B X))) t x
  rw [eval_left,forward_apply] at he
  exact he

lemma value_B (X : A.Joint B) (t x : ℝ) :
    Coeff.atB t x ((A.system B t) X).1 =
    A.M B X * (A.farA t x * B.second x) - B.second x * A.farA t x * A.M B X := by
  have he := Coeff.formula_B (A.first 0) A.linA (B.second 0) B.linB (forward (A.M B X))
    (forward_one _) (forward_top _ _ _ (A.balance B (A.fixed B X))) t x
  rw [eval_right,forward_apply] at he
  exact he

lemma dual_A (X : A.Joint B) (t x : ℝ) :
    Coeff.atA t x ((A.system B t) X).2 =
    A.M B X * (A.first x * B.farB t x)ᴴ - (B.farB t x * A.first x)ᴴ * A.M B X := by
  have he := Coeff.formula_A (A.first 0)ᴴ A.linAᴴ (B.second 0)ᴴ B.linBᴴ (reverse (A.M B X))
    (reverse_one _) (reverse_top _ _ _ (A.dual_balance B X)) t x
  rw [eval_adj,eval_left,far_adj,reverse_apply] at he
  rw [conjTranspose_mul,conjTranspose_mul]
  exact he

lemma dual_B (X : A.Joint B) (t x : ℝ) :
    Coeff.atB t x ((A.system B t) X).2 =
    A.M B X * (A.farA t x * B.second x)ᴴ - (B.second x * A.farA t x)ᴴ * A.M B X := by
  have he := Coeff.formula_B (A.first 0)ᴴ A.linAᴴ (B.second 0)ᴴ B.linBᴴ (reverse (A.M B X))
    (reverse_one _) (reverse_top _ _ _ (A.dual_balance B X)) t x
  rw [eval_adj,eval_right,far_adj,reverse_apply] at he
  rw [conjTranspose_mul,conjTranspose_mul]
  exact he

end Row
end Kpz.Yangian.Mixed
