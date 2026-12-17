import Kpz.ThermalRegister.TraceLeak
import Kpz.ThermalCurrent.VertexShiftSums

/-!
# A single opposite-half estimate for an entire stack

The commutator and the endpoint each grow at most linearly with the
number of copies. The comparison of Gibbs states is performed only once.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Train

open Filter

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    {T : Train η R} {W : Train η S} {P B D M q : ℝ} {r j : ℕ}
    {A : CutSeries γ d}

def stackFactor (d : ℕ) := 1 + (Fintype.card (Fin d × Fin d) : ℝ)^2

lemma stackFactor_one (d : ℕ) : 1 ≤ stackFactor d :=
  le_add_of_nonneg_right (sq_nonneg _)

lemma stack_price (hq : 2 ≤ q) (hp : 0 ≤ P) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (d r j : ℕ) :
    P * (D + (r * (stackFactor d * (j * ε)) + (1/q)^r) * M) ≤
      P * stackFactor d * (D + (r * (j*ε) + (1/q)^r) * M) := by
  have hq' : 0 < q := by linarith
  have hf := stackFactor_one d
  rw [mul_assoc P]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [mul_add (stackFactor d),← mul_assoc (stackFactor d) (_+_) M,mul_add (stackFactor d),
    mul_left_comm (r:ℝ)]
  exact add_le_add (le_mul_of_one_le_left hd hf)
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hf)) hm)

omit [Nonempty γ] in
lemma stack_limits (hε : T.B ≤ ε) (hB : W.B + j*ε ≤ B) :
    W.B ≤ B ∧ (T.stackTrain j).B ≤ B ∧ (T.stackTrain j).B + W.B ≤ B := by
  have he := (T.local_term 0 true).nonneg.trans hε
  have hw := (W.local_term 0 true).nonneg
  rw [stackTrain_cost]
  have hu := mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg j)
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans hB,
    hu.trans ((le_add_of_nonneg_left hw).trans hB),
    (add_le_add hu le_rfl).trans (by rw [add_comm]; exact hB)⟩

theorem Leakage.stack {F : Gate (Regs α j × γ) d} {Z : Train η F}
    (g : Leakage η β B q P) (hq : 2 ≤ q) (hp : 0 ≤ P)
    (hw : W.FixedEnds) (hz : Z.FixedEnds) (b : Bool)
    (heq : ∀ n, (T.stackTrain j).paired W b (edges n) (n+2) = Z.centre n)
    (hε : T.B ≤ ε) (hc : EntryControl R ε) (hB : W.B + j*ε ≤ B) (hZ : Z.B ≤ B)
    (hr : 1 ≤ r) (hs : ∀ᶠ n in atTop, Middle n r (A n)) (hm : W.NormBound β A M)
    (hd : 0 ≤ D) (ht : W.HalfBound β (!b) A D) :
    Z.HalfBound β (!b) (fun n => insertSide (R.pow j) b (n+2) (A n))
      (P * stackFactor d * (D + (r * (j*ε) + (1/q)^r) * M)) := by
  obtain ⟨hw',ht',_⟩ := stack_limits hε hB
  have he := (T.local_term 0 true).nonneg.trans hε
  have hu : (T.stackTrain j).B ≤ stackFactor d * (j*ε) := by
    rw [stackTrain_cost]
    exact (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg j)).trans
      (le_mul_of_one_le_left (by positivity) (stackFactor_one _))
  have hv : EntryControl (R.pow j) (stackFactor d * (j*ε)) := by
    refine (hc.pow j).mono ?_
    unfold stackFactor FreshGate.loss
    rw [mul_left_comm (j:ℝ),add_mul,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  exact (g _ _ _ _ ht' hw' hZ hw hz heq hu hv hr hs hm hd ht).mono
    (stack_price hq hp hd hm.nonneg _ _ _)

/-- Both half-space estimates for a whole stack, with a common
constant independent of its height and of the input train. -/
def StackLeakage (η : Bond d) (β B q C : ℝ) : Prop :=
  ∀ {α γ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {R : Gate α d} {S : Gate γ d} {j : ℕ} {F : Gate (Regs α j × γ) d}
    (T : Train η R) (W : Train η S) (Z : Train η F) (b : Bool),
    W.FixedEnds → Z.FixedEnds → Z.B ≤ B →
    (∀ n, (T.stackTrain j).paired W b (edges n) (n+2) = Z.centre n) →
    ∀ {ε : ℝ}, T.B ≤ ε → W.B + j*ε ≤ B → EntryControl R ε →
    ∀ {r : ℕ} {A : CutSeries γ d} {M D : ℝ},
      1 ≤ r → (∀ᶠ n in atTop, Middle n r (A n)) → W.NormBound β A M →
      0 ≤ D → (∀ u, W.HalfBound β u A D) →
      Z.HalfBound β b (fun n => insertSide (R.pow j) b (n+2) (A n)) (C*D) ∧
      Z.HalfBound β (!b) (fun n => insertSide (R.pow j) b (n+2) (A n))
        (C * (D + (r * (j*ε) + (1/q)^r) * M))

theorem stack_leakage (η : Bond d) (β B : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 1 ≤ C ∧ StackLeakage η β B q C := by
  obtain ⟨P,hP,g⟩ := uniform_leakage η β B hq
  let C := max (pullCap η β B + 1) (P * stackFactor d)
  have hC : 1 ≤ C := le_max_of_le_left (le_add_of_nonneg_left (pullCap_nonneg _ _ _))
  refine ⟨C,hC,?_⟩
  intro α γ _ _ _ _ _ _ R S j F T W Z b hw hz hZ heq ε hε hB hc r A M D hr hs hm hd ht
  obtain ⟨hw',ht',_⟩ := stack_limits hε hB
  constructor
  · refine ((T.stackTrain j).insert_half_bound W β b heq hm (ht b) hd).mono ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (le_max_of_le_left (add_le_add (pullPrice_le β ht' hw') le_rfl)) hd
  · have he := (T.local_term 0 true).nonneg.trans hε
    have hM := hm.nonneg
    have hq' : 0 < q := by linarith
    exact (g.stack hq hP hw hz b heq hε hc hB hZ hr hs hm hd (ht _)).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

variable {C : ℝ}

theorem StackLeakage.right (g : StackLeakage η β B q C)
    (hT : T.FixedEnds) (hW : W.FixedEnds) (hε : T.B ≤ ε)
    (hB : W.B + j*ε ≤ B) (hc : EntryControl R ε)
    (hr : 1 ≤ r) (hs : ∀ᶠ n in atTop, Middle n r (A n)) (hm : W.NormBound β A M)
    (hd : 0 ≤ D) (ht : ∀ b, W.HalfBound β b A D) :
    ((T.stackTrain j).combine W).HalfBound β true
      (fun n => includeRight (R.pow j) (n+2) (A n)) (C * D) ∧
    ((T.stackTrain j).combine W).HalfBound β false
      (fun n => includeRight (R.pow j) (n+2) (A n))
      (C * (D + (r * (j*ε) + (1/q)^r) * M)) :=
  g T W _ true hW ((hT.stackTrain j).combine hW) (stack_limits hε hB).2.2
    (fun _ => rfl) hε hB hc hr hs hm hd ht

theorem StackLeakage.left (g : StackLeakage η β B q C)
    (hT : T.FixedEnds) (hW : W.FixedEnds) (hε : T.B ≤ ε)
    (hB : W.B + j*ε ≤ B) (hc : EntryControl R ε)
    (hr : 1 ≤ r) (hs : ∀ᶠ n in atTop, Middle n r (A n)) (hm : W.NormBound β A M)
    (hd : 0 ≤ D) (ht : ∀ b, W.HalfBound β b A D) :
    (W.combine (T.stackTrain j)).HalfBound β false
      (fun n => includeLeft (R.pow j) (n+2) (A n)) (C * D) ∧
    (W.combine (T.stackTrain j)).HalfBound β true
      (fun n => includeLeft (R.pow j) (n+2) (A n))
      (C * (D + (r * (j*ε) + (1/q)^r) * M)) := by
  have hz : ((T.stackTrain j).append W).B ≤ B := by
    change W.B + (T.stackTrain j).B ≤ B
    rw [add_comm]
    exact (stack_limits hε hB).2.2
  have h := g T W _ false hW ((hT.stackTrain j).append hW) hz
    (fun _ => rfl) hε hB hc hr hs hm hd ht
  simp only [insertSide_left] at h
  exact ⟨HalfBound.of_change (Equiv.prodComm _ _) h.1,HalfBound.of_change (Equiv.prodComm _ _) h.2⟩

end Kpz.ThermalTransport.Train
