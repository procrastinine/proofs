import Kpz.ThermalCorrected.StageLevels

/-!
# The terms of the average over the registers

A word chooses for every block the number of registers that pass through the chain. The other registers of the block stay at the first sites. The average of an observable is
a sum over all words, and each term is a unitary conjugation by the rows of the chosen registers and by a matrix that restores the order of the registers.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

section Words
variable {ι : Type}

/-- A choice of the number of used registers in every block. -/
def Word : List (List ι) → Type
  | [] => Unit
  | T :: L => Fin T.length × Word L

namespace Word

instance finite : (L : List (List ι)) → Fintype (Word L)
  | [] => inferInstanceAs (Fintype Unit)
  | T :: L => letI := finite L; inferInstanceAs (Fintype (Fin T.length × Word L))

/-- The registers that pass through the chain, the last block first. -/
def moved : (L : List (List ι)) → Word L → List ι
  | [], _ => []
  | T :: L, (j,w) => moved L w++T.drop (T.length-j)

/-- The registers that stay. -/
def rest : (L : List (List ι)) → Word L → List ι
  | [], _ => []
  | T :: L, (j,w) => T.take (T.length-j)++rest L w

/-- The weight of a word. -/
def weight : (L : List (List ι)) → Word L → ℝ
  | [], _ => 1
  | T :: L, (_,w) => (T.length:ℝ)⁻¹*weight L w

theorem weight_nonneg (L : List (List ι)) (w : Word L) : 0 ≤ weight L w := by
  induction L with
  | nil => exact zero_le_one
  | cons T L ih => exact mul_nonneg (by positivity) (ih w.2)

theorem weight_sum (L : List (List ι)) (h : ∀ T ∈ L, T ≠ []) : ∑ w, weight L w = 1 := by
  induction L with
  | nil =>
    change ∑ _w : Unit, (1:ℝ) = 1
    simp
  | cons T L ih =>
    change ∑ w : Fin T.length × Word L, (T.length:ℝ)⁻¹*weight L w.2 = 1
    have hT : (T.length:ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.mpr (h T List.mem_cons_self)).ne'
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,ih fun T' h' => h T' (List.mem_cons_of_mem T h')]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hT]

theorem moved_mem {L : List (List ι)} {w : Word L} {i : ι} (h : i ∈ moved L w) : i ∈ L.flatten := by
  induction L with
  | nil => exact absurd h (List.not_mem_nil)
  | cons T L ih =>
    rw [List.flatten_cons,List.mem_append]
    exact (List.mem_append.mp h).elim (fun h' => .inr (ih h')) fun h' => .inl (List.mem_of_mem_drop h')

theorem rest_mem {L : List (List ι)} {w : Word L} {i : ι} (h : i ∈ rest L w) : i ∈ L.flatten := by
  induction L with
  | nil => exact absurd h (List.not_mem_nil)
  | cons T L ih =>
    rw [List.flatten_cons,List.mem_append]
    exact (List.mem_append.mp h).elim (fun h' => .inl (List.mem_of_mem_take h')) fun h' => .inr (ih h')

/-- The registers of a word are a rearrangement of all registers. -/
theorem perm (L : List (List ι)) (w : Word L) : (rest L w++moved L w).Perm L.flatten := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons T L ih =>
    have h₁ : (T.take (T.length-w.1)++rest L w.2++(moved L w.2++T.drop (T.length-w.1))).Perm (T.take (T.length-w.1)++(T.drop (T.length-w.1)++(rest L w.2++moved L w.2))) := by
      rw [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc]
      exact List.perm_append_comm
    refine h₁.trans ?_
    rw [← List.append_assoc,List.take_append_drop,List.flatten_cons]
    exact List.Perm.append_left _ (ih w.2)

theorem nodup {L : List (List ι)} (h : L.flatten.Nodup) (w : Word L) : (rest L w++moved L w).Nodup := (perm L w).nodup_iff.mpr h

end Word
end Words

namespace Registers
variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι) (V : Network HalfSpin.rows)

/-- The matrix of the registers in one term of the average. -/
def arrange : (L : List (List ι)) → Word L → Mat Ω
  | [], _ => 1
  | T :: L, (j,w) => arrange L w*R.sort V L.flatten (T.drop (T.length-j))

theorem arrange_unit {L : List (List ι)} (h : L.flatten.Nodup) (w : Word L) : (R.arrange V L w)ᴴ*R.arrange V L w = 1 := by
  induction L with
  | nil => simp [arrange]
  | cons T L ih =>
    have h' : (T++L.flatten).Nodup := h
    obtain ⟨-,hA,hTA⟩ := List.nodup_append.mp h'
    have h₁ := R.sort_unit V (A:=L.flatten) (B:=T.drop (T.length-w.1)) fun i hi hh => hTA i (List.mem_of_mem_drop hi) i hh rfl
    change (R.arrange V L w.2*R.sort V L.flatten (T.drop (T.length-w.1)))ᴴ*(R.arrange V L w.2*R.sort V L.flatten (T.drop (T.length-w.1))) = 1
    calc _ = (R.sort V L.flatten (T.drop (T.length-w.1)))ᴴ*((R.arrange V L w.2)ᴴ*R.arrange V L w.2)*R.sort V L.flatten (T.drop (T.length-w.1)) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ih hA w.2,Matrix.mul_one,h₁]

theorem arrange_commutant {L : List (List ι)} (w : Word L) {D : List ι} (h : ∀ i ∈ D, i ∉ L.flatten) : R.arrange V L w ∈ R.commutant D := by
  induction L with
  | nil => exact fun _ _ _ => Commute.one_right _
  | cons T L ih =>
    have h₁ (i : ι) (hi : i ∈ D) : i ∉ T ∧ i ∉ L.flatten := by
      have := h i hi
      rw [List.flatten_cons,List.mem_append,not_or] at this
      exact this
    exact R.commutant_mul (ih w.2 fun i hi => (h₁ i hi).2) (R.sort_commutant (fun i hi => (h₁ i hi).2) fun i hi hh => (h₁ i hi).1 (List.mem_of_mem_drop hh))

end Registers

section Terms
variable {d : ℕ} [NeZero d] {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {γ : ℝ} (P : RegisterRows R d e γ) (V : Network HalfSpin.rows)

/-- The unitary matrix of one term of the average. -/
def carry (n : ℕ) (L : List (List ι)) (w : Word L) : Joint Ω d (n+1) :=
  (P.list (n+1) (Word.moved L w) 0 (n+1) : Joint Ω d (n+1))*auxHom Ω (Cfg d (n+1)) (R.arrange V L w)

omit [Nonempty Ω] in
theorem carry_unit (n : ℕ) {L : List (List ι)} (h : L.flatten.Nodup) (w : Word L) : (carry P V n L w)ᴴ*carry P V n L w = 1 := by
  have h₁ := (RegisterEnds.list_unit (P:=P) (n:=n) (Word.moved L w) 0 (n+1)).2
  calc _ = (auxHom Ω (Cfg d (n+1)) (R.arrange V L w))ᴴ*((P.list (n+1) (Word.moved L w) 0 (n+1) : Joint Ω d (n+1))ᴴ*(P.list (n+1) (Word.moved L w) 0 (n+1) : Joint Ω d (n+1)))*
        auxHom Ω (Cfg d (n+1)) (R.arrange V L w) := by rw [carry,conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h₁,Matrix.mul_one,conjTranspose_auxHom,← map_mul,R.arrange_unit V h w,map_one]

private theorem swap_middle {A : Type*} [Semigroup A] (p s : A) {a b : A} (h : Commute a b) : p*b*(a*s) = p*a*(b*s) := by
  rw [mul_assoc,← mul_assoc b,← h.eq,mul_assoc a,mul_assoc]

/-- One more block multiplies the matrix of a term by the rows of the new registers. -/
theorem carry_cons (n : ℕ) {T : List ι} {L : List (List ι)} (h : (T++L.flatten).Nodup) (j : Fin T.length) (w : Word L) :
    carry P V n (T::L) (j,w) = carry P V n L w*((P.list (n+1) (T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1))*
      auxHom Ω (Cfg d (n+1)) (R.sort V L.flatten (T.drop (T.length-j)))) := by
  obtain ⟨hT,-,hTA⟩ := List.nodup_append.mp h
  have h₁ : R.arrange V L w ∈ R.commutant (T.drop (T.length-j)) := R.arrange_commutant V w fun i hi hh => hTA i (List.mem_of_mem_drop hi) i hh rfl
  have h₂ : Commute (auxHom Ω (Cfg d (n+1)) (R.arrange V L w)) (P.list (n+1) (T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1)) :=
    P.list_apart _ (Registers.Free.aux h₁) (OnSites.aux (S:=∅) _) (Nat.zero_le _) (Finset.disjoint_empty_right _)
  change (P.list (n+1) (Word.moved L w++T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1))*auxHom Ω (Cfg d (n+1)) (R.arrange V L w*R.sort V L.flatten (T.drop (T.length-j))) = _
  rw [P.list_append,map_mul,carry]
  exact swap_middle _ _ h₂

/-- The exact average is a sum over the words. -/
theorem exactAverage_words (η ξ : Bond d) (S : Cartesian (One d)) (β : ℝ) (O₀ : Mat (Cfg 2 1)) (n r c : ℕ) {L : List (List ι)} (h : L.flatten.Nodup) :
    exactAverage η ξ S β P V O₀ n r c L = ∑ w, ((Word.weight L w : ℝ):ℂ)•turnBy (carry P V n L w)ᴴ (carried (R.amplitude V O₀ []) (cutFlow η ξ S β Ω n c r)) := by
  induction L with
  | nil =>
    change carried (R.amplitude V O₀ []) (cutFlow η ξ S β Ω n c r) = ∑ _w : Unit, ((1:ℝ):ℂ)•turnBy ((1 : Joint Ω d (n+1))*auxHom Ω (Cfg d (n+1)) 1)ᴴ _
    simp [turn_one]
  | cons T L ih =>
    have h' : (T++L.flatten).Nodup := h
    rw [exactAverage,ih (List.nodup_append.mp h').2.1]
    change _ = ∑ w : Fin T.length × Word L, (((T.length:ℝ)⁻¹*Word.weight L w.2 : ℝ):ℂ)•turnBy (carry P V n (T::L) (w.1,w.2))ᴴ (carried (R.amplitude V O₀ []) (cutFlow η ξ S β Ω n c r))
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [turnBy_sum,turnBy_sum,smul_sum]
    refine sum_congr rfl fun w _ => ?_
    have hs (U X : Joint Ω d (n+1)) (c : ℂ) : turnBy U (c•X) = c•turnBy U X := by simp only [turnBy,Matrix.mul_smul,Matrix.smul_mul]
    rw [hs,hs,smul_smul,turnBy_comp,turnBy_comp,carry_cons P V n h',conjTranspose_mul,conjTranspose_mul,conjTranspose_auxHom,Complex.ofReal_mul]

end Terms
end Kpz.ThermalCorrected
