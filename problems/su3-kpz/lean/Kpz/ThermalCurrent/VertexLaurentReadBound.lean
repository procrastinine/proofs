import Kpz.ThermalCurrent.VertexLaurentUnused
import Kpz.ThermalCurrent.VertexLaurentErasure

/-!
# Uniform decay on the unused sublist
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


variable {p : ℕ} {C q χ e : ℝ} {X : Mat (Cfg d m)}

/-- The estimate is first proved on the canonical carriers, without
spectators. This formulation includes the empty earlier list. -/
def ReadBound (X : Mat (Cfg d m)) (p : ℕ) (C q : ℝ) :=
  ∀ l : List ℕ, (∀ s ∈ l, 1 ≤ s) → ∀ t : ℕ, 1 ≤ t →
    ∀ e : ℝ, 0 < e → e ≤ 1 → mass l t ≤ e^2 → ∀ n : ℕ,
    normalizedHS ((W.read m t (slots T l) ^ n)
      (siteHom (Carrier T l) _ X)) ≤ C * (q^n + e^p)

open Filter

lemma read_bound (T : Ladder V h) (Q : RationalSquare V)
    (hN : 0 < N)
    (hχ : 0 < χ) (hp : 0 < p) (m : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
      ∀ W : Network T, W.square = Q → W.u = u →
      ∀ X : Mat (Cfg d m), physicalLap (generators V m) X = (χ:ℂ) • X →
        W.ReadBound X p (coeffCost X * C) q := by
  filter_upwards [erasure T Q hN hχ hp m] with u h
  obtain ⟨C,q,hC,hq,hq',hr⟩ := h
  refine ⟨C,q,hC,hq,hq',?_⟩
  intro W hs hu Y hy l hl t ht e he ha hb n
  rw [read,future_slots,hs,hu,row,hu,mul_assoc]
  exact hr l hl t ht e he ha hb Y hy n

lemma mass_map (l : List ℕ) (t : ℕ) :
    mass l t = (l.map fun s : ℕ => ((s:ℝ)/t)^2).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [mass_cons,ih,List.map_cons,List.sum_cons]

variable {W}

lemma ReadBound.apply [Nonempty α] (hd : W.ReadBound X p C q)
    (ha : Separated A) (hp : Higher A 0) (ht : 1 ≤ t)
    (he : 0 < e) (he' : e ≤ 1) (hm : mass (labels A) t ≤ e^2) (n : ℕ) :
    normalizedHS ((W.read m t A ^ n) (siteHom α _ X)) ≤ C * (q^n + e^p) := by
  obtain ⟨l,f,hf,_⟩ := ha.realize
  have hl : ∀ s ∈ l, 1 ≤ s := by
    intro s hs
    have h₁ : s ∈ labels A := by rwa [hf,labels_map,slots_labels,List.mem_reverse]
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h₁
    exact hp i hi
  rw [hf,labels_map,slots_labels,mass_map,List.map_reverse,List.sum_reverse,←mass_map] at hm
  rw [hf,←extendStar_site f,←read_map,normalizedHS_hom]
  exact hd l hl t ht e he he' hm n

lemma Resolved.bound [Nonempty α] {L R : List (Slot T α)} {H : PairM α (Cfg d m)}
    (hr : W.Resolved A H L R) (hd : W.ReadBound X p C q)
    (ha : Separated A) (hp : Higher A 0) (hl : Lower A t) (ht : 1 ≤ t)
    (he : 0 < e) (he' : e ≤ 1) (hm : mass (labels A) t ≤ e^2) (n : ℕ) :
    normalizedHS ((W.read m t A ^ n) (turnBy Hᴴ (siteHom α _ X))) ≤
      C * (q^n + e^p) := by
  have hg : Separated (L++R) :=
    (hr.perm.pairwise_iff (fun h => Slot.Apart.symm h)).mpr ha
  have hs : mass (labels (L++R)) t = mass (labels A) t :=
    by rw [mass_map,mass_map]; exact ((hr.perm.map Slot.level).map _).sum_eq
  have hv : mass (labels L) t ≤ mass (labels (L++R)) t := by
    rw [show labels (L++R) = labels L ++ labels R from List.map_append,
      mass_map,mass_map,List.map_append,List.sum_append,← mass_map,← mass_map]
    exact le_add_of_nonneg_right (mass_nonneg _ _)
  rw [hr.read_norm ha hl]
  exact hd.apply (separated_iff.mp hg).1
    (fun i hi => hp i (hr.perm.mem_iff.mp (List.mem_append_left _ hi))) ht he he'
    (hv.trans (hs.le.trans hm)) n

end Network
end Laurent
end Kpz.ThermalCurrent
