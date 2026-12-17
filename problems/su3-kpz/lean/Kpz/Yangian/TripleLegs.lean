import Kpz.Yangian.MixedInterchange

/-!
# Pair interchanges in a product of three auxiliary spaces

Transporting an exchange equation through an algebra embedding adds
a spectator register. The same local interchange can therefore be
used in either order of reversing three rows.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

open Kpz.Profile.Cut


namespace Triple

section Algebra

variable {R : Type*} [Monoid R] {A B C M N L : R}

def Swaps (M A B : R) := M * A * B = B * A * M

lemma Swaps.prefix (h : Swaps M A B) (hc : Commute M C) :
    M * (C*A*B) = C*B*A * M := by
  rw [← mul_assoc M,← mul_assoc M,hc.eq,mul_assoc C M,mul_assoc C (M*A),
    show M*A*B = _ from h]
  simp only [mul_assoc]

lemma Swaps.suffix (h : Swaps M A B) (hc : Commute M C) :
    M * (A*B*C) = B*A*C * M := by
  rw [← mul_assoc M,← mul_assoc M,show M*A*B = _ from h,mul_assoc (B*A),hc.eq]
  simp only [mul_assoc]

lemma reverse (hm : Swaps M A B) (hn : Swaps N A C) (hl : Swaps L B C)
    (hmc : Commute M C) (hnb : Commute N B) (hla : Commute L A) :
    M*N*L * (A*B*C) = C*B*A * (M*N*L) ∧ L*N*M * (A*B*C) = C*B*A * (L*N*M) := by
  constructor
  · rw [mul_assoc (M*N) L,hl.prefix hla,← mul_assoc (M*N),mul_assoc M N,hn.suffix hnb,
      ← mul_assoc M,hm.prefix hmc]
    simp only [mul_assoc]
  · rw [mul_assoc (L*N) M,hm.suffix hmc,← mul_assoc (L*N),mul_assoc L N,hn.prefix hnb,
      ← mul_assoc L,hl.suffix hla]
    simp only [mul_assoc]

end Algebra

lemma Swaps.map {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M A B : Mat ι} (h : Swaps M A B) (f : Mat ι →ₐ[ℂ] Mat κ) :
    Swaps (f M) (f A) (f B) := by
  unfold Swaps at *
  simpa only [map_mul] using congrArg f h

def exchange (M : PairM α β) (A : PairM α δ) (B : PairM β δ) :=
  emb12 M * emb13 A * emb23 B = emb23 B * emb13 A * emb12 M

lemma exchange.pair {M : PairM α β} {A : PairM α δ} {B : PairM β δ}
    (h : exchange M A B) :
    Swaps (firstTwo α β δ M) (left α β δ A) (right α β δ B) := by
  apply (reindexAlgEquiv ℂ ℂ (Equiv.prodAssoc α β δ)).injective
  simp only [map_mul,as_first,as_left,as_right]
  exact h

lemma extension_left (f : Mat α →ₐ[ℂ] Mat β) (A : PairM α δ) :
    extend δ (extend γ f) (left α γ δ A) =
      left β γ δ (extend δ f A) := by
  apply ext_entry
  intro i j
  rw [entry_extend,entry_extend,entry_extend,entry_extend,extend_auxHom]

lemma extension_right (f : Mat α →ₐ[ℂ] Mat β) (B : PairM γ δ) :
    extend δ (extend γ f) (right α γ δ B) = right β γ δ B := by
  apply ext_entry
  intro i j
  rw [entry_extend,entry_extend,entry_extend,extend_siteHom]

lemma exchange.ambient {M : PairM α γ} {A : PairM α δ} {C : PairM γ δ}
    (h : exchange M A C) (f : Mat α →ₐ[ℂ] Mat β) :
    Swaps (firstTwo β γ δ (extend γ f M))
      (left β γ δ (extend δ f A)) (right β γ δ C) := by
  have he := h.pair.map (extend δ (extend γ f))
  rw [extension_left,extension_right] at he
  exact (show extend δ (extend γ f) (firstTwo α γ δ M) = firstTwo β γ δ (extend γ f M)
    from extend_auxHom _ _ _) ▸ he

lemma independent {κ : Type} [Fintype κ] [DecidableEq κ]
    {f : Mat α →ₐ[ℂ] Mat κ} {g : Mat β →ₐ[ℂ] Mat κ}
    (h : ∀ X Y, Commute (f X) (g Y)) (M : PairM α γ) (B : PairM β δ) :
    Commute (firstTwo κ γ δ (extend γ f M))
      (left κ γ δ (extend δ g B)) := by
  apply ext_entry
  intro i j
  rw [entry_aux_mul,entry_mul_aux,entry_extend,entry_extend]
  apply ext_entry
  intro p q
  rw [entry_mul_aux,entry_aux_mul,entry_extend]
  exact (h _ _).eq

variable (α β γ δ)
abbrev one := (left (α × β) γ δ).comp (left α β δ)
abbrev two := (left (α × β) γ δ).comp (right α β δ)
abbrev three := right (α × β) γ δ
variable {α β γ δ}

lemma cross {A : PairM α δ} {B : PairM β δ} {C : PairM γ δ}
    {M : PairM α β} {N : PairM α γ} {L : PairM β γ}
    (hm : exchange M A B) (hn : exchange N A C) (hl : exchange L B C) :
    let X := firstTwo α β γ M
    let Y := left α β γ N
    let Z := right α β γ L
    let U := one α β γ δ A
    let V := two α β γ δ B
    let W := three α β γ δ C
    auxHom _ _ (X*Y*Z) * (U*V*W) = W*V*U * auxHom _ _ (X*Y*Z) ∧
    auxHom _ _ (Z*Y*X) * (U*V*W) = W*V*U * auxHom _ _ (Z*Y*X) := by
  dsimp only
  simp only [map_mul]
  have h₁ := hm.pair.map (left (α × β) γ δ)
  have hx : left (α × β) γ δ (firstTwo α β δ M) =
      auxHom _ δ (firstTwo α β γ M) := extend_auxHom _ _ _
  rw [hx] at h₁
  refine reverse h₁ (hn.ambient (auxHom α β)) (hl.ambient (siteHom α β)) ?_ ?_ ?_
  · apply ext_entry
    intro i j
    rw [entry_aux_mul,entry_mul_aux,entry_extend]
    exact (comm_pair _ _).eq
  · exact independent comm_pair N B
  · exact independent (fun X Y => (comm_pair Y X).symm) L A

end Triple
end Kpz.Yangian.Mixed
