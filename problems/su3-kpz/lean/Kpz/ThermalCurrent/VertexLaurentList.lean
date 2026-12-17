import Kpz.ThermalCurrent.VertexLaurentCauchy
import Kpz.Yangian.LadderRigidity

/-!
# Lists of quadratic registers

We put the most recent factor on the right in the tensor product. Each
crossing with an added register is an ordered product of pairwise
crossings. The order is fixed also when a level occurs repeatedly.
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

open ShortRoot


def Slots (ι : ℕ → Type) : List ℕ → Type
  | [] => Unit
  | s::l => Slots ι l × ι s

instance slotsFin (ι : ℕ → Type) [∀ j, Fintype (ι j)] :
    ∀ l, Fintype (Slots ι l)
  | [] => inferInstanceAs (Fintype Unit)
  | s::l =>
    letI := slotsFin ι l
    inferInstanceAs (Fintype (Slots ι l × ι s))

instance slotsDec (ι : ℕ → Type) [∀ j, DecidableEq (ι j)] :
    ∀ l, DecidableEq (Slots ι l)
  | [] => inferInstanceAs (DecidableEq Unit)
  | s::l =>
    letI := slotsDec ι l
    inferInstanceAs (DecidableEq (Slots ι l × ι s))

instance slotsNe (ι : ℕ → Type) [∀ j, Nonempty (ι j)] :
    ∀ l, Nonempty (Slots ι l)
  | [] => inferInstanceAs (Nonempty Unit)
  | s::l =>
    letI := slotsNe ι l
    inferInstanceAs (Nonempty (Slots ι l × ι s))

variable (T : Ladder V h)

abbrev Carrier : List ℕ → Type := Slots T.Carrier

def oldSpin (a : Fin N) : ∀ l, Mat (Carrier T l)
  | [] => 0
  | s::l => Mixed.pair (oldSpin a l) ((T.register s).T a)

def oldSeries (u w : ℝ) : ∀ l, Row (Carrier T l) (Fin d)
  | [] => 1
  | s::l => fuse (oldSeries u w l) (normalized (T.register s) u (s/w))

def rowProduct (L : ∀ s, PairM (T.Carrier s) γ) :
    ∀ l, PairM (Carrier T l) γ
  | [] => 1
  | s::l => join (rowProduct L l) (L s)

variable [NeZero d] (Q : RationalSquare V) (u : ℝ)

def single (s t : ℕ) : PairM (T.Carrier s) (T.Carrier t) :=
  (T.interchange Q s t (u*s) (u*t)).choose

def crossing (l : List ℕ) (t : ℕ) : PairM (Carrier T l) (T.Carrier t) :=
  rowProduct T (fun s => single T Q u s t) l

lemma crossing_nil (t : ℕ) : crossing T Q u [] t = 1 := rfl

lemma crossing_cons (l : List ℕ) (s t : ℕ) :
    crossing T Q u (s::l) t = join (crossing T Q u l t) (single T Q u s t) := rfl

lemma crossing_unit (l : List ℕ) (t : ℕ) :
    (crossing T Q u l t)ᴴ * crossing T Q u l t = 1 ∧
    crossing T Q u l t * (crossing T Q u l t)ᴴ = 1 := by
  induction l with
  | nil => simp [crossing_nil]
  | cons s l ih =>
    obtain ⟨hm,hn,_⟩ := (T.interchange Q s t (u*s) (u*t)).choose_spec
    exact ⟨join_unit ih.1 hm,join_unit' ih.2 hn⟩

lemma crossing_commute (l : List ℕ) (t : ℕ) (a : Fin N) :
    Commute (crossing T Q u l t) (Mixed.pair (oldSpin T a l) ((T.register t).T a)) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons s l ih =>
    exact join_rotates ih ((T.interchange Q s t (u*s) (u*t)).choose_spec.2.2.1 a)

lemma crossing_formal (l : List ℕ) (hl : ∀ s ∈ l, 1 ≤ s) (ht : 1 ≤ t) (hu : 1 ≤ u) :
    Crosses (crossing T Q u l t) (oldSeries T u (u*t) l)
      (numerator (T.register t) u u⁻¹) := by
  induction l with
  | nil => exact Crosses.one _
  | cons s l ih =>
    have hw : 0 < u * t := by exact mul_pos (by linarith) (by positivity)
    have ha := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    exact ha.fuse (normalized_crosses (hl s (by simp)) ht
      (mul_div_cancel₀ _ hw.ne') (by field_simp : u * (t:ℝ) * u⁻¹ = t)
      (T.interchange Q s t (u*s) (u*t)).choose_spec.2.2.2)

end Laurent
end Kpz.ThermalCurrent
