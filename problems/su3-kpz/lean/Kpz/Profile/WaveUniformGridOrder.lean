import Kpz.Profile.WaveUniformVisit

/-!
# Ordering the labels on two axes

Each step uses a list of distinct labels. Taking the two lists
of steps in reverse chronological order makes an earlier vertex
a suffix of every later one, up to permutation.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {R : ℝ} {s : ι → RowLabel}
  {L : List ι} {i : ι}

def steps (A : ℕ → List ι) : ℕ → List ι
  | 0 => []
  | k+1 => A k ++ steps A k

def corner (A B : ℕ → List ι) (a b : ℕ) := steps A a ++ steps B b

section
variable (A B : ℕ → List ι) {a b k l : ℕ}

omit [Fintype ι] in
lemma steps_tail (h : a ≤ k) : ∃ L, steps A k = L ++ steps A a := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[],rfl⟩
  | succ k _ ih =>
    obtain ⟨L,hl⟩ := ih
    exact ⟨A k ++ L,by rw [steps,hl,List.append_assoc]⟩

omit [Fintype ι] in
lemma corner_tail (ha : a ≤ k) (hb : b ≤ l) :
    ∃ L, (corner A B k l).Perm (L ++ corner A B a b) := by
  obtain ⟨X,hX⟩ := steps_tail A ha
  obtain ⟨Y,hY⟩ := steps_tail B hb
  refine ⟨X++Y,?_⟩
  simp only [corner,hX,hY,List.append_assoc]
  exact (List.perm_append_comm_assoc _ _ _).append_left X

omit [Fintype ι] in
lemma corner_left (a b : ℕ) : corner A B (a+1) b = A a ++ corner A B a b := by
  rw [corner,corner,steps,List.append_assoc]

omit [Fintype ι] in
lemma corner_right (a b : ℕ) : (corner A B a (b+1)).Perm (B b ++ corner A B a b) := by
  rw [corner,corner,steps]
  exact List.perm_append_comm_assoc _ _ _

omit [Fintype ι] in
lemma corner_next (a b : ℕ) : (corner A B (a+1) (b+1)).Perm
    ((A a ++ B b) ++ corner A B a b) := by
  rw [corner_left,List.append_assoc]
  exact (corner_right A B a b).append_left _

omit [Fintype ι] in
lemma corner_nodup (hd : (corner A B k l).Nodup) (ha : a ≤ k) (hb : b ≤ l) :
    (corner A B a b).Nodup := by
  obtain ⟨L,hL⟩ := corner_tail A B ha hb
  exact (hL.nodup hd).of_append_right

end

variable (hs : ∀ i, Small R (s i)) (w : ℂ) (j : Fin n)

omit [Fintype ι] in
lemma logVariance_perm {M : List ι} (hp : L.Perm M) :
    logVariance hs w j L = logVariance hs w j M := (hp.map _).sum_eq

omit [Fintype ι] in
lemma variance_span (A : ℕ → List ι) {k : ℕ} {V : ℝ}
    (he : ∀ i < k, logVariance hs w j (A i) ≤ V) (a b : ℕ) (hb : a+b ≤ k) :
    logVariance hs w j (steps A (a+b)) - logVariance hs w j (steps A a) ≤ V*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,steps,logVariance_append,Nat.cast_succ]
    linarith only [ih (by omega),he (a+b) (by omega)]

omit [Fintype ι] in
lemma corner_span (A B : ℕ → List ι) {k : ℕ} {V : ℝ}
    (he : ∀ i < k, logVariance hs w j (A i) ≤ V)
    (hf : ∀ i < k, logVariance hs w j (B i) ≤ V) (a b l : ℕ) (ha : a+l ≤ k) (hb : b+l ≤ k) :
    logVariance hs w j (corner A B (a+l) (b+l)) - logVariance hs w j (corner A B a b)
      ≤ 2*V*l := by
  rw [corner,corner,logVariance_append,logVariance_append]
  linarith only [variance_span hs w j A he a l ha,variance_span hs w j B hf b l hb]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
