module

public import Mbl.Heisenberg.Rotation.History
public import Mbl.Heisenberg.Rotation.Reconstruct
public import Mbl.Heisenberg.Rotation.Localized

/-!
# The expansion represents an actual unitary conjugation

For a fixed terminal collection of diagonal terms, evaluate every earlier
stage with its correction functions. Agreement below the current length
is enough to reconstruct the generator. Each advance then realizes the
Taylor polynomial, and closing a scale leaves the represented matrix
unchanged.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Real Mbl.Memory
open scoped Matrix.Norms.L2Operator Classical

variable {b : Grid} {M : Finset Span} {I : Span} {r q : ℕ} {a V z : Pool b}
  {C : Certificate b q} {d : Data b} {F : Corrections b} {ω : Sample} {W T K Q : ℝ}

def Represents (d : Data b) (F : Corrections b) (W K : ℝ) (ω : Sample)
    (r : ℕ) (V : Pool b) (M : Finset Span) : Prop :=
  V.Hermitian d F ω ∧ ∃ U : Op b.volume, Localized b M K U ∧
    ‖coords U ((W⁻¹ : ℝ) • H b.volume W ω) - (levelOp d F ω r + V.op d F ω)‖ ≤
      M.card * exp (-20000*K*b.n)

lemma Represents.initial (hd : Prepared d W T K Q) (hK : 1 ≤ K)
    (hx : Success C.toFamily d F K b.full ω) :
    Represents d F W K ω 1 (Pool.initial b) ∅ := by
  have hg : d.good 1 b.n ω := by
    intro k hk hl hr
    exact hx.clear k hk (by simp only [Grid.full]; omega) (by simp only [Grid.full]; omega)
  obtain ⟨U,hu,he⟩ := (hd.initial ω hg).localized hK
  refine ⟨Pool.initial_hermitian hd,U,hu,?_⟩
  rw [level_one,Pool.initial_op hd,he,sub_self,norm_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le

lemma Represents.close (h : Represents d (z.corrections d) W K ω r V M)
    (hz : z.Auxiliary) (hag : Pool.Agrees (a ∪ V.frozen r) z (r+1))
    (ha : ∀ X ∈ a, X.span.len < r) (hv : ∀ X ∈ V, X.Valid) :
    Represents d (z.corrections d) W K ω (r+1) (V.rest r) M := by
  obtain ⟨he,U,hu,hb⟩ := h
  refine ⟨he.rest r,U,hu,?_⟩
  rw [Pool.frozen_transfer hag ha hz hv he]
  exact hb

lemma Represents.turn (h : Represents d (z.corrections d) W K ω I.len V M)
    (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (hx : Success C.toFamily d (z.corrections d) K b.full ω)
    (hz : z.Auxiliary) (hi : I.Valid b) (hl : I.len < b.n) (hn : I ∉ M) (hr : V.Ready I) :
    Represents d (z.corrections d) W K ω I.len
      (Pool.advance (z.generators I (V.pick I)) V I b.n) (insert I M) := by
  obtain ⟨he,U,hu,hb⟩ := h
  have hg := Pool.generator hz hr hi hl
  have ht (X : Tree b) (hX : X ∈ V.pick I) := (Pool.mem_pick.mp hX).2
  have hsk := Pool.generators_skew hd hz hx hr.pick.valid ht (he.pick I)
  have hbr := Pool.generators_bracket hd hz hx hr.pick.valid ht
  have hnorm := Pool.generator_norm hd hs hx hg.valid hi hg.extent
    (fun X hX => (hg.longer X hX).le)
  have hloc := hu.turn hn hi hs.one hsk.op (Pool.op_commute hd _ _ hg.valid)
    (Pool.op_supported hd _ _ hg.valid hg.extent) hnorm
  refine ⟨Pool.advance_hermitian hd hg hr hsk he b.n,_,hloc,?_⟩
  have hsmall : ‖(z.generators I (V.pick I)).op d (z.corrections d) ω‖ ≤ exp (-49000*K) := by
    refine hnorm.trans (exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ I.len by exact_mod_cast hi.len_pos)
      hs.positive.le]
  have htay := rotate_bound hsk.op hbr hs.one b.npos hsmall
    (Pool.total_norm hd hs hx hr.pick.valid) (Pool.total_norm hd hs hx hr.keep.valid)
  rw [← V.op_split I] at htay
  rw [Collar.coords_compose,Pool.advance_op hd hg hr,card_insert_of_notMem hn,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ htay)
  rw [←coords_sub,coords_norm (rotate_unitary hsk.op)]
  exact hb

theorem History.evaluate (h : History b r a V M)
    (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (hz : z.Auxiliary) (hx : Success C.toFamily d (z.corrections d) K b.full ω)
    (hag : Pool.Agrees a z r) : Represents d (z.corrections d) W K ω r V M := by
  induction h with
  | initial => exact Represents.initial hd hs.one hx
  | @turn r a V M I _ hi he hl hn hr ih =>
    subst r
    rw [Pool.generators_congr (I := I) (a := a) (a' := z) hag]
    exact (ih hag).turn hd hs hx hz hi hl hn hr
  | close _ ha hv ih => exact (ih hag.previous).close hz hag ha hv

/-- A diagonal approximation in a basis whose effect on both boundary
bonds is controlled simultaneously. -/
def Diagonalized (b : Grid) (W K : ℝ) (ω : Sample) : Prop :=
  ∃ (M : Finset Span) (U : Op b.volume) (E : Config b.volume → ℝ),
    M ⊆ Span.all b ∧ Localized b M K U ∧
    ‖coords U ((W⁻¹ : ℝ) • H b.volume W ω) - realDiag E‖ ≤ exp (-100*K*b.n)

private lemma approximation_bound (hM : M ⊆ Span.all b) (hK : 1 ≤ K) :
    M.card * exp (-20000*K*b.n) + exp (-50000*K*b.n) ≤ exp (-100*K*b.n) := by
  have hn : (1:ℝ) ≤ b.n := by exact_mod_cast b.npos
  have hm : (b.n:ℝ) ≤ K*b.n := le_mul_of_one_le_left (by positivity) hK
  have hc : (M.card:ℝ) ≤ (b.n:ℝ)^2 := by rw [sq]; exact_mod_cast count_le hM
  have h₁ : (M.card:ℝ)+1 ≤ exp (4*(K*b.n)) :=
    le_trans (by nlinarith) (three_square_exp hn hm)
  have h₂ : exp (-50000*K*b.n) ≤ exp (-20000*K*b.n) := exp_le_exp.mpr (by linarith)
  refine (add_le_add_right h₂ _).trans ?_
  rw [← add_one_mul]
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]
  linarith

lemma History.diagonalized (h : History b b.n a V M)
    (hd : Prepared d W T K Q) (hs : Small q b T K Q)
    (ha : a.Auxiliary) (hx : Success C.toFamily d (a.corrections d) K b.full ω)
    (hv : ∀ X ∈ V, X.Valid) (hl : ∀ X ∈ V, b.n ≤ X.span.len) :
    Diagonalized b W K ω := by
  obtain ⟨_,U,hu,hb⟩ := h.evaluate hd hs ha hx (fun _ _ => Iff.rfl)
  refine ⟨M,U,level d (a.corrections d) ω b.n,h.visited,hu,?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hb ?_).trans (approximation_bound h.visited hs.one))
  rw [levelOp,add_sub_cancel_left]
  exact Pool.end_norm hd hs hx hv hl

open Mbl.Intervals Mbl.Probability.Front MeasureTheory

theorem diagonalization (hd : Prepared d W T K Q) (hs : Small q b T K Q) (C : Certificate b q) :
    ∃ G : Set Sample, MeasurableSet[localSpace field b.volume] G ∧
      exp (-(exp (-T)*b.length)) ≤ disorder.real G ∧ ∀ ω ∈ G, Diagonalized b W K ω := by
  obtain ⟨a,V,M,h,ha,hv,hl⟩ := History.exists_final b
  obtain ⟨G,hm,hp,hx⟩ := ha.success hd hs C
  exact ⟨G,hm,hp,fun ω hω => h.diagonalized hd hs ha (hx ω hω) hv hl⟩

end Mbl.Heisenberg.Rotation

