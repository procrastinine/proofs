import Kpz.ThermalCurrent.VertexLaurentPhase
import Kpz.ThermalCurrent.VertexLaurentTriple

/-!
# Crossings and physical sweeps in a common register

The braid for three distinct levels is needed only up to a phase.
In the subsequent products the order of copies at one level is fixed,
so no identity at a collision of equal levels is required.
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


structure Network (T : Ladder V h) where
  square : RationalSquare V
  u : ℝ
  agrees : ∀ r s t : ℕ, r < s → s < t →
    let M := Mixed.firstTwo _ _ (T.Carrier t) (single T square u r s)
    let U := Mixed.left _ (T.Carrier s) _ (single T square u r t)
    let L := Mixed.right (T.Carrier r) _ _ (single T square u s t)
    Phase (M*U*L) (L*U*M)

namespace Network

variable (W : Network T)

def link (i j : Slot T α) : Mat α :=
  insertPair i.put j.put (single T W.square W.u i.level j.level)

def sweep (m : ℕ) (i : Slot T α) : PairM α (Cfg d m) :=
  extendStar (Cfg d m) i.put (((T.register i.level).gate (W.u*i.level)).Ug (r:=m))

def wire (t : ℕ) (i : Slot T α) : PairM α (T.Carrier t) :=
  extendStar (T.Carrier t) i.put (single T W.square W.u i.level t)

def last (T : Ladder V h) (α : Type) [Fintype α] [DecidableEq α] (t : ℕ) :
    Slot T (α × T.Carrier t) := ⟨t,siteStar α _⟩

def push (i : Slot T α) (δ : Type) [Fintype δ] [DecidableEq δ] : Slot T (α × δ) :=
  i.map (auxStar α δ)

lemma last_apart (i : Slot T α) (t : ℕ) :
    (push i (T.Carrier t)).Apart (last T α t) := fun X Y => Mixed.comm_pair (i.put X) Y

lemma link_map (f : Emb α β) (i j : Slot T α) :
    f (W.link i j) = W.link (i.map f) (j.map f) :=
  insertPair_map _ _ f _

lemma sweep_map (f : Emb α β) (i : Slot T α) (m : ℕ) :
    extendStar (Cfg d m) f (W.sweep m i) = W.sweep m (i.map f) := rfl

lemma wire_map (f : Emb α β) (i : Slot T α) (t : ℕ) :
    extendStar (T.Carrier t) f (W.wire t i) = W.wire t (i.map f) := rfl

lemma link_last (t : ℕ) (i : Slot T α) :
    W.link (push i (T.Carrier t)) (last T α t) = W.wire t i :=
  extendStar_physical i.put _

lemma sweep_unit (m : ℕ) (i : Slot T α) : IsUnitary (W.sweep m i) := by
  let R := (T.register i.level).gate (W.u*i.level)
  have hu : IsUnitary (R.Ug (r:=m)) := R.Ug_unitary.1
  exact hu.map _

lemma wire_unit (t : ℕ) (i : Slot T α) : IsUnitary (W.wire t i) := by
  have hu : IsUnitary (single T W.square W.u i.level t) :=
    (single_unit T W.square W.u _ _).1
  exact hu.map _

lemma link_unit (hij : i.Apart j) : IsUnitary (W.link i j) := by
  have hu : IsUnitary (single T W.square W.u i.level j.level) :=
    (single_unit T W.square W.u _ _).1
  rw [link,← productStar_apply i.put j.put hij]
  exact hu.map _

lemma link_comm (hij : i.Apart j) (hir : i.Apart r) :
    i.Orthogonal (W.link j r) :=
  fun X => (insertPair_commutes _ _ _ (i.put X) (fun Y => (hij X Y).symm)
    (fun Y => (hir X Y).symm)).symm

lemma links_commute {k : Slot T α} (hir : i.Apart r) (hik : i.Apart k)
    (hjr : j.Apart r) (hjk : j.Apart k) :
    Commute (W.link i j) (W.link r k) :=
  insertPair_commutes _ _ _ _ (W.link_comm hir hik) (W.link_comm hjr hjk)

lemma sweep_commute (m : ℕ) {X : Mat α} (hx : i.Orthogonal X) :
    Commute (W.sweep m i) (auxHom α _ X) :=
  extendStar_commutes _ _ _ hx

lemma wire_commute (t : ℕ) {X : Mat α} (hx : i.Orthogonal X) :
    Commute (W.wire t i) (auxHom α _ X) :=
  extendStar_commutes _ _ _ hx

lemma pass (m : ℕ) (hij : i.Apart j) :
    auxHom α _ (W.link i j) * (W.sweep m i * W.sweep m j) =
      W.sweep m j * W.sweep m i * auxHom α _ (W.link i j) := by
  have he := (single_sweep T W.square W.u i.level j.level 0 (lI m) (lI_nodup m)).ambient
    i.put j.put hij
  unfold rung at he
  rw [add_zero,add_zero] at he
  exact he

lemma braid (hij : i.Apart j) (hir : i.Apart r) (hjr : j.Apart r)
    (h : i.level < j.level) (h' : j.level < r.level) :
    Phase (W.link i j * W.link i r * W.link j r)
      (W.link j r * W.link i r * W.link i j) := by
  obtain ⟨Z,h₁,h₂,h₃⟩ := triple_embedding i.put j.put r.put hij hir hjr
  have hp := (W.agrees _ _ _ h h').map Z
  simp only [map_mul,h₁,h₂,h₃] at hp
  exact hp

lemma wire_braid (t : ℕ) (hij : i.Apart j) (h : i.level < j.level)
    (h' : j.level < t) :
    Phase (auxHom α _ (W.link i j) * W.wire t i * W.wire t j)
      (W.wire t j * W.wire t i * auxHom α _ (W.link i j)) := by
  have he := W.braid (hij.map (auxStar α (T.Carrier t))) (last_apart i t)
    (last_apart j t) h h'
  change Phase (W.link (push i _) (push j _) * W.link (push i _) _ * W.link (push j _) _)
    (W.link (push j _) _ * W.link (push i _) _ * W.link (push i _) (push j _)) at he
  simp only [link_last] at he
  rw [← show auxHom α _ (W.link i j) =
    W.link (push i (T.Carrier t)) (push j (T.Carrier t))
    from W.link_map (auxStar _ _) i j] at he
  exact he

end Network
end Laurent
end Kpz.ThermalCurrent
