module

public import Mbl.Probability.Leibniz
public import Mbl.Probability.Pencil

/-!
# Differentiated eigenvalue equations

We keep values and all mixed derivatives indexed by a finite set of
labels. These equations are imposed separately at every sample point.
They allow multiplicities, repeated directions, and arbitrary common
higher derivatives of the Hamiltonian in the auxiliary variables.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

namespace Jet

variable (u v : Finset α → ι → ℂ) (H : Finset α → Matrix ι ι ℂ) (f : Finset α → ℝ)

/-- Derivatives of an overlap. -/
def overlap := pair (fun T U => star (u T) ⬝ᵥ v U)

/-- Derivatives of a matrix element with a fixed observable. -/
def transition (W : Matrix ι ι ℂ) := pair (fun T U => elem (u T) W (v U))

/-- Derivatives of a matrix applied to a vector. -/
def action (H : Finset α → Matrix ι ι ℂ) (v : Finset α → ι → ℂ) :=
  pair (fun T U => H T *ᵥ v U)

/-- Derivatives of an energy times a vector. -/
def scale (f : Finset α → ℝ) (v : Finset α → ι → ℂ) :=
  pair (fun T U => (f T : ℂ) • v U)

lemma transition_flip (W : Matrix ι ι ℂ) (S : Finset α) :
    transition u v W S = pair (fun U T => elem (u T) W (v U)) S :=
  flip S _

lemma overlap_flip (S : Finset α) :
    overlap u v S = pair (fun U T => star (u T) ⬝ᵥ v U) S :=
  flip S _

lemma overlap_action_right (S : Finset α) :
    overlap u (action H v) S = pair (fun T U => transition u v (H T) U) S := by
  unfold transition
  rw [← swap S (fun A T B => elem (u A) (H T) (v B))]
  simp only [overlap, action, pair, dotProduct_sum, elem]

lemma overlap_action_left (hH : ∀ T, (H T).IsHermitian) (S : Finset α) :
    overlap (action H u) v S = pair (fun T U => transition u v (H T) U) S := by
  simp only [transition_flip]
  rw [← swap S (fun B T A => elem (u A) (H T) (v B)), overlap_flip]
  simp only [action, pair, star_sum, sum_dotProduct, star_mulVec, (hH _).eq,
    elem, dotProduct_mulVec]

lemma overlap_scale_right (S : Finset α) :
    overlap u (scale f v) S = pair (fun T U => (f T : ℂ) * overlap u v U) S := by
  simp only [overlap, pair_mul]
  rw [← swap S (fun A T B => (f T : ℂ) * (star (u A) ⬝ᵥ v B))]
  simp only [pair, scale, dotProduct_sum, dotProduct_smul, smul_eq_mul]

lemma overlap_scale_left (S : Finset α) :
    overlap (scale f u) v S = pair (fun T U => (f T : ℂ) * overlap u v U) S := by
  simp only [overlap_flip, pair_mul]
  rw [← swap S (fun B T A => (f T : ℂ) * (star (u A) ⬝ᵥ v B))]
  simp only [pair, scale, star_sum, sum_dotProduct, star_smul, smul_dotProduct,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal]

lemma transition_sub (V W : Matrix ι ι ℂ) (S : Finset α) :
    transition u v V S - transition u v W S = transition u v (V - W) S := by
  simp only [transition, pair, elem, sub_mulVec, dotProduct_sub, sum_sub_distrib]

lemma transition_smul (c : ℂ) (W : Matrix ι ι ℂ) (S : Finset α) :
    transition u v (c • W) S = c * transition u v W S := by
  simp only [transition, pair, elem, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_sum]

@[simp] lemma transition_zero (S : Finset α) : transition u v 0 S = 0 := by
  simp [transition, pair, elem]

end Jet

open Jet

/-- A normalized eigenpair and all of its differentiated equations. The
empty subset specifies the ordinary eigenpair. -/
structure JetState (H : Finset α → Matrix ι ι ℂ) where
  energy : Finset α → ℝ
  vec : Finset α → ι → ℂ
  unit : ∀ S, overlap vec vec S = if S = ∅ then 1 else 0
  eigen : action H vec = scale energy vec

namespace JetState

variable {H G : Finset α → Matrix ι ι ℂ} (p : JetState H) (z : JetState G)

def base : State (H ∅) where
  energy := p.energy ∅
  vec := p.vec ∅
  unit := by simpa [overlap] using p.unit ∅
  eigen := by simpa [action, scale] using congrFun p.eigen ∅

lemma left (hH : ∀ T, (H T).IsHermitian) (v : Finset α → ι → ℂ) (S : Finset α) :
    pair (fun T U => transition p.vec v (H T) U) S =
      pair (fun T U => (p.energy T : ℂ) * overlap p.vec v U) S := by
  rw [← overlap_action_left _ _ _ hH, p.eigen, overlap_scale_left]

lemma right (v : Finset α → ι → ℂ) (S : Finset α) :
    pair (fun T U => transition v p.vec (H T) U) S =
      pair (fun T U => (p.energy T : ℂ) * overlap v p.vec U) S := by
  rw [← overlap_action_right, p.eigen, overlap_scale_right]

lemma energy_difference (hH : ∀ T, (H T).IsHermitian) (S : Finset α) :
    pair (fun T U => transition p.vec z.vec (H T - G T) U) S =
      pair (fun T U => ((p.energy T - z.energy T : ℝ) : ℂ) * overlap p.vec z.vec U) S := by
  have h := congrArg₂ (· - ·) (p.left hH z.vec S) (z.right p.vec S)
  simp only [pair_sub, transition_sub, ← sub_mul, ← Complex.ofReal_sub] at h
  exact h

lemma energy_line (hH : ∀ T, (H T).IsHermitian)
    {s t : ℝ} {V : Matrix ι ι ℂ}
    (h : ∀ T, H T - G T = if T = ∅ then ((s - t : ℝ) : ℂ) • V else 0) (S : Finset α) :
    ((s - t : ℝ) : ℂ) * transition p.vec z.vec V S =
      ∑ T ∈ S.powerset, ((p.energy (S \ T) - z.energy (S \ T) : ℝ) : ℂ) *
        overlap p.vec z.vec T := by
  have hh := p.energy_difference z hH S
  have hg (T U) : transition p.vec z.vec (H T - G T) U =
      if T = ∅ then ((s - t : ℝ) : ℂ) * transition p.vec z.vec V U else 0 := by
    by_cases hT : T = ∅ <;> simp [h, hT, transition_smul]
  simp only [hg, pair_left_zero] at hh
  exact hh.trans (flip _ _)


variable {X : Type*} (s : X → ℝ) {A : X → Finset α → Matrix ι ι ℂ}
    (u : ∀ x, JetState (A x)) {V : Matrix ι ι ℂ}

lemma rank_elem (v w : X → Finset α → ι → ℂ) (S : Finset α) :
    KernelRank (fun x y => overlap (v x) (w y) S) (2 ^ S.card * Fintype.card ι) := by
  unfold overlap pair
  refine KernelRank.mono (KernelRank.sum (K := fun T x y => star (v x T) ⬝ᵥ w y (S \ T))
    S.powerset (fun _ => Fintype.card ι) ?_) ?_
  · exact fun T _ => KernelRank.of_dot (fun x => star (v x T)) (fun y => w y (S \ T))
      (fun _ _ => rfl)
  · simp [card_powerset]

/-- Response data follow solely from the normalized equations and the
affine dependence in the selected coordinate. -/
def response (hA : ∀ x T, (A x T).IsHermitian)
    (h : ∀ x y T, A x T - A y T = if T = ∅ then ((s x - s y : ℝ) : ℂ) • V else 0) :
    JetResponse ℂ s (fun T x => (u x).energy T) (Fintype.card ι) where
  R T x y := overlap (u x).vec (u y).vec T
  M T x y := transition (u x).vec (u y).vec V T
  unit x := by simp [(u x).unit]
  stationary T hT x := by simp [(u x).unit, hT]
  bound x y := by
    rw [overlap, pair_empty]
    exact (u x).base.overlap_le_one (u y).base
  rankR T := rank_elem (fun x => (u x).vec) (fun y => (u y).vec) T
  rankM T := rank_elem (fun x => (u x).vec) (fun y U => V *ᵥ (u y).vec U) T
  energy S x y := (u x).energy_line (u y) (hA x) (h x y) S

end JetState

/-- Simultaneous test over every normalized solution of the equations. -/
def JetVisible (A : Finset α → Matrix ι ι ℂ) (V : Matrix ι ι ℂ)
    (S : Finset α) (c δ η : ℝ) : Prop :=
  ∃ p : JetState A, |p.energy S - c| ≤ δ ∧ η ≤ ‖transition p.vec p.vec V S‖

variable {A : ℝ → Finset α → Matrix ι ι ℂ} {V : Matrix ι ι ℂ}
    (hA : ∀ x T, (A x T).IsHermitian)
    (h : ∀ x y T, A x T - A y T = if T = ∅ then ((x - y : ℝ) : ℂ) • V else 0)
    {δ η : ℝ}

include hA h in
theorem affine_jet_cover (S : Finset α) (c : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ t : Finset ℝ, t.card ≤ 2 * cost (Fintype.card ι) S.card ∧
      {x | JetVisible (A x) V S c δ η} ⊆
        ⋃ z ∈ t, Set.Icc (z - 4 * δ / η) (z + 4 * δ / η) := by
  let X := Σ x, JetState (A x)
  let P := JetState.response (A := fun z : X => A z.1) (V := V) (fun z => z.1)
    (fun z => z.2) (fun z => hA z.1) (fun z w => h z.1 w.1)
  obtain ⟨t,ht,hs⟩ := P.cover S c hδ hη
  exact ⟨t, ht, fun x ⟨p,hp⟩ => hs ⟨⟨x,p⟩, hp, rfl⟩⟩

include hA h in
theorem affine_jet_measure (S : Finset α) {μ : Measure ℝ} {q : ℝ → ℝ≥0∞}
    (hμ : IntervalBound μ q) (c : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | JetVisible (A x) V S c δ η} ≤
      2 * cost (Fintype.card ι) S.card * q (8 * δ / η) := by
  let X := Σ x, JetState (A x)
  let P := JetState.response (A := fun z : X => A z.1) (V := V) (fun z => z.1)
    (fun z => z.2) (fun z => hA z.1) (fun z w => h z.1 w.1)
  refine (measure_mono ?_).trans (P.measure S hμ c hδ hη)
  exact fun x ⟨p,hp⟩ => ⟨⟨x,p⟩, hp, rfl⟩

end Mbl.Probability
