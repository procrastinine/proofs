import Kpz.ThermalCurrent.VertexLaurentAscending

/-!
# One scale of the tracial estimate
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


variable {X : Mat (Cfg d m)} {Y : PairM α (Cfg d m)} {x y p l : ℕ} {C q e : ℝ}

lemma term_norm (ha : Independent B A) (n : ℕ) :
    normalizedHS (W.term A B Y n) = normalizedHS Y := by
  have hi : Independent (B.take (B.length-n)) A :=
    fun i hi => ha i (List.mem_of_mem_take hi)
  rw [term,turnBy,conjTranspose_conjTranspose,
    normalizedHS_conj (W.ascFactor_unit _ hi _).right]

variable [Nonempty α]

lemma term_correlation (ha : Separated (A++B)) (hl : AtLevel B t) (hy : Supported A Y)
    (hxy : x ≤ y) (hb : y ≤ B.length) :
    paired (W.term A B Y x) (W.term A B Y y) =
      paired Y ((W.read m t A ^ (y-x)) Y) := by
  let P := B.take (B.length-y)
  let D := (B.drop (B.length-y)).take (y-x)
  let S := B.drop (B.length-x)
  have h₀ : B.length-y + (y-x) = B.length-x := by omega
  have h₁ : B.take (B.length-x) = P++D := by rw [←h₀,List.take_add]
  have h₂ : B.drop (B.length-y) = D++S := by
    simpa only [List.drop_drop,h₀] using
      (List.take_append_drop (y-x) (B.drop (B.length-y))).symm
  have he : P++D++S = B := by rw [←h₁,List.take_append_drop]
  have hd : D.length = y-x := by
    rw [show D = (B.drop (B.length-y)).take (y-x) from rfl,List.length_take,List.length_drop]
    omega
  obtain ⟨ha,hb,hi⟩ := separated_iff.mp ha
  rw [←he] at hb hi hl
  obtain ⟨_,hD,hp⟩ := separated_iff.mp (separated_iff.mp hb).1
  have hm (i) (h : i ∈ D) : i ∈ P++D++S :=
    List.mem_append_left _ (List.mem_append_right _ h)
  have hQ : Independent P A :=
    fun i h => hi.symm i (List.mem_append_left _ (List.mem_append_left _ h))
  have hR : Independent A D := fun i h j hj => hi i h j (hm j hj)
  rw [term,term,h₁,h₂]
  exact (W.correlation ha hD hR hQ hp.symm (fun i h => hl i (hm i h)) hy hy S).trans
    (by rw [hd])

variable {W}

lemma Mixture.variance (h : W.Mixture A X Y)
    (hd : W.ReadBound X p C q) (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : Separated (A++B)) (hp : Higher A 0) (hl : Lower A t)
    (hb : AtLevel B t) (hK : 0 < B.length) (ht : 1 ≤ t)
    (he : 0 < e) (he' : e ≤ 1) (hm : mass (labels A) t ≤ e^2) (l : ℕ) :
    normalizedHS (W.asc A B Y)^2 ≤
      ((2*l+1:ℕ):ℝ)/B.length * normalizedHS Y^2 + normalizedHS X * (C * (q^l + e^p)) := by
  have hx := normalizedHS_nonneg X
  refine avg_bound hK (sq_nonneg _) (by positivity) ?_ ?_
  · intro i _
    rw [W.term_norm (separated_iff.mp ha).2.2.symm]
  intro i j hij hj
  rw [W.term_correlation ha hb h.supported (by omega) hj.le]
  refine (Complex.re_le_norm _).trans ((paired_norm ..).trans
    (mul_le_mul h.bound ?_ (normalizedHS_nonneg _) hx))
  exact (h.read hd (separated_iff.mp ha).1 hp hl ht he he' hm _).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (pow_le_pow_of_le_one hq hq' (show l ≤ j-i by omega)) _) hC)

end Network
end Laurent
end Kpz.ThermalCurrent
