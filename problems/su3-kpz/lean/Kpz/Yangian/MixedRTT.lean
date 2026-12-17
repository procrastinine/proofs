import Kpz.Yangian.MixedLegs
import Kpz.LaxFamily.WedgeSutherland
import Kpz.LaxFamily.PermInterchange

/-!
# Products of rows satisfying a common physical exchange relation

When the two registers are disjoint their gates act on separate factors
at different physical sites. Moving past each of the two registers
therefore exchanges the two ordered rows, in either register order.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

def RTT (A B : PairM α γ) (R : PairM γ γ) : Prop :=
  emb12 A * emb13 B * emb23 R = emb23 R * emb13 B * emb12 A

lemma entry_12 (A : PairM α γ) (i j k l : γ) :
    entry (i,j) (k,l) (emb12 A) = (1 : Mat γ) j l • entry i k A := by
  ext a b
  rw [entry_apply,emb12_apply,Matrix.smul_apply,entry_apply,Matrix.one_apply,smul_eq_mul,mul_comm]

lemma entry_13 (B : PairM α γ) (i j k l : γ) :
    entry (i,j) (k,l) (emb13 B) = (1 : Mat γ) i k • entry j l B := by
  ext a b
  rw [entry_apply,emb13_apply,Matrix.smul_apply,entry_apply,Matrix.one_apply,smul_eq_mul,mul_comm]

omit [DecidableEq α] in
lemma entry_1213 (A B : PairM α γ) (i j k l : γ) :
    entry (i,j) (k,l) (emb12 A * emb13 B) = entry i k A * entry j l B := by
  ext a b
  simp only [entry_apply,Matrix.mul_apply,Fintype.sum_prod_type,emb12_apply,emb13_apply,Finset.sum_ite_irrel,Finset.sum_const_zero,
    mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte]

omit [DecidableEq α] in
lemma entry_1312 (A B : PairM α γ) (i j k l : γ) :
    entry (i,j) (k,l) (emb13 B * emb12 A) = entry j l B * entry i k A := by
  ext a b
  simp only [entry_apply,Matrix.mul_apply,Fintype.sum_prod_type,emb12_apply,emb13_apply,
    mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte]

lemma cross (A : PairM α γ) (B : PairM β γ) :
    Commute (emb12 (left α β γ A)) (emb13 (right α β γ B)) ∧
    Commute (emb12 (right α β γ B)) (emb13 (left α β γ A)) := by
  constructor <;> apply ext_entry <;> rintro ⟨i,j⟩ ⟨k,l⟩ <;>
    rw [entry_1213,entry_1312,entry_extend,entry_extend]
  · exact (comm_pair _ _).eq
  · exact (comm_pair _ _).symm.eq

lemma extend_12 (f : Mat α →ₐ[ℂ] Mat β) (A : PairM α γ) :
    extend (γ × γ) f (emb12 A) = emb12 (extend γ f A) := by
  apply ext_entry
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [entry_extend,entry_12,entry_12,entry_extend,map_smul]

lemma extend_13 (f : Mat α →ₐ[ℂ] Mat β) (A : PairM α γ) :
    extend (γ × γ) f (emb13 A) = emb13 (extend γ f A) := by
  apply ext_entry
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [entry_extend,entry_13,entry_13,entry_extend,map_smul]

lemma RTT.map {A B : PairM α γ} {R : PairM γ γ} (h : RTT A B R)
    (f : Mat α →ₐ[ℂ] Mat β) : RTT (extend γ f A) (extend γ f B) R := by
  unfold RTT at *
  have he := congrArg (extend (γ × γ) f) h
  simp only [map_mul,extend_12,extend_13,emb23_eq,← siteHom_apply,extend_siteHom] at he ⊢
  exact he

lemma RTT.smul {A B : PairM α γ} {R : PairM γ γ} (h : RTT A B R)
    (c d : ℂ) : RTT (c • A) (d • B) R := by
  unfold RTT at *
  simp only [emb12_smul,emb13_smul,smul_mul_assoc,mul_smul_comm,h,smul_comm c d]

lemma RTT.product {A B C D : PairM α γ} {R : PairM γ γ}
    (h : RTT A B R) (g : RTT C D R)
    (hc : Commute (emb12 C) (emb13 B)) (hd : Commute (emb12 A) (emb13 D)) :
    RTT (A*C) (B*D) R := by
  unfold RTT at *
  rw [emb12_mul,emb13_mul,← mul_assoc, mul_assoc (emb12 A),hc.eq]
  simp only [mul_assoc] at g ⊢
  rw [g,← mul_assoc (emb12 A),← mul_assoc _ (emb23 R)]
  rw [h]
  simp only [mul_assoc]
  rw [← mul_assoc (emb12 A),hd.eq,mul_assoc]

lemma RTT.both {A A' : PairM α γ} {B B' : PairM β γ} {R : PairM γ γ}
    (h : RTT A A' R) (g : RTT B B' R) :
    RTT (left α β γ A * right α β γ B) (left α β γ A' * right α β γ B') R ∧
    RTT (right α β γ B * left α β γ A) (right α β γ B' * left α β γ A') R :=
  ⟨(h.map _).product (g.map _) (cross A' B).2 (cross A B').1,
   (g.map _).product (h.map _) (cross A B').1 (cross A' B).2⟩

lemma RTT.variation {X Y X' Y' : PairM α γ} {R : PairM γ γ}
    (hx : RTT X Y R) (hy : RTT X' Y' R)
    (M : Mat α) {D E : PairM α γ}
    (hd : D = auxHom α γ M * X - X' * auxHom α γ M)
    (he : E = auxHom α γ M * Y - Y' * auxHom α γ M) :
    (emb12 D * emb13 Y + emb12 X' * emb13 E) * emb23 R =
      emb23 R * (emb13 E * emb12 X + emb13 Y' * emb12 D) := by
  let W := auxHom α (γ × γ) M
  have e₁ : emb12 (κ':=γ) (auxHom α γ M) = W := emb12_aux_eq M
  have e₂ : emb13 (κ:=γ) (auxHom α γ M) = W := (emb13_auxHom M).trans e₁
  have e₃ : Commute W (emb23 R) := by
    rw [emb23_eq]
    exact comm_pair _ _
  have e₄ (U V U' V' : TripleM α γ γ) :
      (W*U-U'*W)*V + U'*(W*V-V'*W) = W*(U*V)-(U'*V')*W := by
    noncomm_ring
  simp only [hd,he,← emb12Hom_apply,← emb13Hom_apply,map_sub,map_mul]
  simp only [emb12Hom_apply,emb13Hom_apply,e₁,e₂]
  unfold RTT at hx hy
  rw [e₄,e₄,sub_mul,mul_sub,mul_assoc W,hx,
    mul_assoc _ W,e₃.eq,← mul_assoc _ (emb23 R),
    hy]
  simp only [mul_assoc]
  rw [← mul_assoc W,e₃.eq,mul_assoc]

end Kpz.Yangian.Mixed
