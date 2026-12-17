import Kpz.ThermalCurrent.VertexLaurentCross

/-!
# Fusing crossings without a choice of associators

Any representation of the auxiliary matrix algebra preserves a
crossing. For representations on two independent factors each
intertwiner commutes with the opposite row. The resulting ordered
product gives the interchange with the entire earlier list.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open PowerSeries (C)


open Kpz.Profile.Cut

abbrev extendRow (δ : Type) [Fintype δ] [DecidableEq δ]
    (f : Mat α →ₐ[ℂ] Mat β) := PowerSeries.map (extend δ f).toRingHom

lemma extend_coefficient (f : Mat α →ₐ[ℂ] Mat β) (F : Row α δ) (k : ℕ) :
    coeff k (extendRow δ f F) = extend δ f (coeff k F) :=
  PowerSeries.coeff_map _ _ _

lemma extend_liftL (f : Mat α →ₐ[ℂ] Mat β) (F : Row α δ) :
    extendRow δ (extend γ f) (liftL α γ δ F) =
      liftL β γ δ (extendRow δ f F) := by
  apply PowerSeries.ext
  intro k
  rw [extend_coefficient]
  change extend δ (extend γ f)
    (coeff k (extendRow δ (auxHom α γ) F)) = coeff k (extendRow δ _ _)
  rw [extend_coefficient,extend_coefficient,extend_coefficient]
  apply ext_entry
  intro i j
  rw [entry_extend,entry_extend,entry_extend,entry_extend,extend_auxHom]

lemma extend_liftR (f : Mat α →ₐ[ℂ] Mat β) (H : Row γ δ) :
    extendRow δ (extend γ f) (liftR α γ δ H) = liftR β γ δ H := by
  apply PowerSeries.ext
  intro k
  rw [extend_coefficient]
  change extend δ (extend γ f)
    (coeff k (extendRow δ (siteHom α γ) H)) = coeff k (extendRow δ _ _)
  rw [extend_coefficient,extend_coefficient]
  apply ext_entry
  intro i j
  rw [entry_extend,entry_extend,entry_extend,extend_siteHom]

lemma Crosses.extend {M : PairM α γ} {F : Row α δ} {H : Row γ δ}
    (h : Crosses M F H) (f : Mat α →ₐ[ℂ] Mat β) :
    Crosses (Cut.extend γ f M) (extendRow δ f F) H := by
  have hc : extendRow δ (Cut.extend γ f) (C (firstTwo α γ δ M)) =
      C (firstTwo β γ δ (Cut.extend γ f M)) := by
    rw [extendRow,PowerSeries.map_C]
    exact congrArg C (extend_auxHom _ _ _)
  have he := congrArg (extendRow δ (Cut.extend γ f)) h
  simp only [map_mul,hc,extend_liftL,extend_liftR] at he
  exact he

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma extends_independent {f : Mat α →ₐ[ℂ] Mat κ} {g : Mat β →ₐ[ℂ] Mat κ}
    (h : ∀ X Y, Commute (f X) (g Y)) (M : PairM α γ) (Z : Mat β) :
    Commute (extend γ f M) (auxHom κ γ (g Z)) := by
  apply ext_entry
  intro i j
  rw [entry_mul_aux,entry_aux_mul,entry_extend]
  exact h _ _

lemma independent_crossing {f : Mat α →ₐ[ℂ] Mat κ} {g : Mat β →ₐ[ℂ] Mat κ}
    (h : ∀ X Y, Commute (f X) (g Y)) (M : PairM α γ) (G : Row β δ) :
    Commute (C (firstTwo κ γ δ (extend γ f M)))
      (liftL κ γ δ (extendRow δ g G)) := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_C]
  change Commute (firstTwo _ _ _ _) (coeff k (extendRow δ (auxHom κ γ) _))
  rw [extend_coefficient,extend_coefficient]
  apply ext_entry
  intro i j
  rw [entry_aux_mul,entry_mul_aux,entry_extend,entry_extend]
  exact extends_independent h _ _

lemma train {R : Type*} [Monoid R] {M N F G H : R}
    (hm : M * F * H = H * F * M) (hn : N * G * H = H * G * N)
    (a : Commute M G) (b : Commute N F) :
    M * N * (F * G) * H = H * (F * G) * (M * N) := by
  simp only [mul_assoc] at hm hn ⊢
  rw [b.left_comm,hn,← mul_assoc H G N,← mul_assoc F,← mul_assoc F H G,
    ← mul_assoc,← mul_assoc M (F * H) G,hm]
  simp only [mul_assoc]
  rw [a.left_comm]

def fuse (F : Row α δ) (G : Row β δ) := liftL α β δ F * liftR α β δ G

def join (M : PairM α γ) (N : PairM β γ) := Mixed.left α β γ M * Mixed.right α β γ N

lemma Crosses.fuse {M : PairM α γ} {N : PairM β γ} {F : Row α δ}
    {G : Row β δ} {H : Row γ δ} (hm : Crosses M F H) (hn : Crosses N G H) :
    Crosses (join M N) (Laurent.fuse F G) H := by
  unfold Crosses join Laurent.fuse
  rw [map_mul,map_mul,map_mul]
  exact train (hm.extend (auxHom α β)) (hn.extend (siteHom α β))
    (independent_crossing comm_pair M G)
    (independent_crossing (fun X Y => (comm_pair Y X).symm) N F)

end Laurent
end Kpz.ThermalCurrent
