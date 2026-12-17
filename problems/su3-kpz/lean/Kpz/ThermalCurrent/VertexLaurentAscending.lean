import Kpz.ThermalCurrent.VertexLaurentAverage
import Kpz.ThermalCurrent.VertexLaurentCorrelation
import Kpz.ThermalCurrent.VertexLaurentReadBound

/-!
# Ascending averages of resolved products

Every linear image is bounded by a uniform bound on individual
products. Keeping this fact through all scales avoids expanding the
growing finite sum.
-/

noncomputable section
set_option linter.unusedSectionVars false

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

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]

namespace Network

variable (W : Network T)


def term (A B : List (Slot T α)) (Y : PairM α (Cfg d m)) (n : ℕ) :=
  turnBy (W.ascFactor m A (B.take (B.length-n)) (B.drop (B.length-n)))ᴴ Y

def asc (A B : List (Slot T α)) (Y : PairM α (Cfg d m)) :=
  avg B.length (W.term A B Y)

lemma asc_map (f : Emb α β) (A B : List (Slot T α)) (Y : PairM α (Cfg d m)) :
    extendStar _ f (W.asc A B Y) =
      W.asc (A.map (Slot.map f)) (B.map (Slot.map f)) (extendStar _ f Y) := by
  simp only [asc,term,avg,map_sum,map_smul,turn_map,star_adj,ascFactor_map,
    List.map_take,List.map_drop,List.length_map]

variable {W} {X : Mat (Cfg d m)} {Y : PairM α (Cfg d m)}

structure Mixture (W : Network T) (A : List (Slot T α))
    (X : Mat (Cfg d m)) (Y : PairM α (Cfg d m)) : Prop where
  supported : Supported A Y
  test : ∀ (F : Module.End ℂ (PairM α (Cfg d m))) (C : ℝ),
    (∀ H L R, W.Resolved A H L R →
      normalizedHS (F (turnBy Hᴴ (siteHom α _ X))) ≤ C) →
    normalizedHS (F Y) ≤ C

namespace Mixture

lemma empty : W.Mixture [] X (siteHom α _ X) where
  supported := fun f _ _ => ⟨_,extendStar_site f X⟩
  test F C hb := by
    simpa only [conjTranspose_one,turnBy,one_mul,mul_one] using
      hb 1 [] [] Resolved.empty

lemma bound [Nonempty α] (h : W.Mixture A X Y) : normalizedHS Y ≤ normalizedHS X := by
  refine h.test (LinearMap.id) _ ?_
  intro H L R hr
  change normalizedHS (turnBy Hᴴ _) ≤ _
  rw [turnBy,conjTranspose_conjTranspose,normalizedHS_conj hr.unit.right]
  exact (normalizedHS_hom (siteStar _ _) _).le

lemma read [Nonempty α] {p : ℕ} {C q e : ℝ} (h : W.Mixture A X Y)
    (hd : W.ReadBound X p C q) (ha : Separated A)
    (hp : Higher A 0) (hl : Lower A t) (ht : 1 ≤ t)
    (he : 0 < e) (he' : e ≤ 1) (hm : mass (labels A) t ≤ e^2) (n : ℕ) :
    normalizedHS ((W.read m t A ^ n) Y) ≤ C * (q^n + e^p) :=
  h.test _ _ fun _ _ _ hr => hr.bound hd ha hp hl ht he he' hm n

lemma layer (h : W.Mixture A X Y) (ha : Separated (A++B))
    (hl : ∀ i ∈ B, Lower A i.level) (hb : 0 < B.length) :
    W.Mixture (A++B) X (W.asc A B Y) where
  supported := by
    intro β _ _ f D hD
    obtain ⟨A',B',_,hA,hB⟩ := List.map_eq_append_iff.mp hD.symm
    obtain ⟨Z,rfl⟩ := h.supported f A' hA.symm
    exact ⟨W.asc A' B' Z,by rw [asc_map,hA,hB]⟩
  test F C hh := by
    rw [asc,avg_map]
    apply avg_le hb
    intro n _
    let P := B.take (B.length-n)
    let S := B.drop (B.length-n)
    have he : A++P++S = A++B := by rw [List.append_assoc,List.take_append_drop]
    have hs : Separated (A++P++S) := he.symm ▸ ha
    have hi : Independent P A := (separated_iff.mp (separated_iff.mp hs).1).2.2.symm
    have hu := W.ascFactor_unit m hi S
    let G := (turnHom _ hu.adj.left).toAlgHom.toLinearMap
    refine h.test (F.comp G) C ?_
    intro H L R hr
    have hg := hr.layer hs (fun i iP => hl i (List.mem_of_mem_take iP))
    rw [he] at hg
    have hd := hh _ _ _ hg
    rw [conjTranspose_mul,←turnBy_comp] at hd
    exact hd

end Mixture

end Network
end Laurent
end Kpz.ThermalCurrent
