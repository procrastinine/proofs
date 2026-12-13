module

public import Mbl.Probability.DeterminantResponse
public import Mathlib.Data.Nat.Log

/-!
# Weighted sums of occupation energies

A fixed number of subsets of the one-particle spectrum may overlap and
may have arbitrary real weights. This includes coefficients in an
arbitrary finite alphabet. For bounded integer coefficients, a binary
expansion gives a logarithmic bound on the number of subsets.
-/

@[expose] public section
noncomputable section

open Finset TrivSqZeroExt

namespace Mbl.Probability

variable {J : Type*} [DecidableEq J]

/-- The coefficient of a level is the sum of the weights of those
subsets that contain it. -/
def OccupationSum (d : J → ℝ) (L : ℕ) : Prop :=
  ∃ m ≤ L, ∃ (c : Fin m → ℝ) (S : Fin m → Finset J),
    ∀ a, d a = ∑ i, if a ∈ S i then c i else 0

namespace OccupationSum

variable {d : J → ℝ} {L : ℕ}

lemma mono (h : OccupationSum d L) {K : ℕ} (hle : L ≤ K) :
    OccupationSum d K := by
  obtain ⟨m, hm, e⟩ := h
  exact ⟨m, hm.trans hle, e⟩

lemma zero : OccupationSum (0 : J → ℝ) 0 :=
  ⟨0, le_rfl, 0, fun _ => ∅, by simp⟩

lemma add_indicator (h : OccupationSum d L) (S : Finset J) (c : ℝ) :
    OccupationSum (fun a => (if a ∈ S then c else 0) + d a) (L+1) := by
  obtain ⟨m, hm, r, T, hr⟩ := h
  refine ⟨m+1, Nat.succ_le_succ hm, Fin.cons c r, Fin.cons S T, fun a => ?_⟩
  simp [Fin.sum_univ_succ, hr]

variable [Fintype J]

lemma of_alphabet (T : Finset ℝ) (h : ∀ a, d a ∈ T) : OccupationSum d T.card := by
  refine ⟨T.card, le_rfl, fun i => T.equivFin.symm i,
    fun i => univ.filter fun a => d a = (T.equivFin.symm i).val, fun a => ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  rw [sum_eq_single_of_mem (T.equivFin ⟨d a, h a⟩) (mem_univ _)]
  · simp
  · intro b _ hb
    apply ite_eq_right
    intro he
    apply hb
    apply T.equivFin.symm.injective
    exact Subtype.ext (by simpa using he.symm)

lemma of_nat {m : ℕ} (w : J → ℕ) (hw : ∀ a, w a < 2 ^ m) :
    OccupationSum (fun a => (w a : ℝ)) m := by
  induction m generalizing w with
  | zero =>
    have he (a : J) : w a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hw a))
    simp only [he, Nat.cast_zero]
    exact zero
  | succ m ih =>
    let w' (a : J) := if w a < 2 ^ m then w a else w a - 2 ^ m
    have hw' (a : J) : w' a < 2 ^ m := by
      have h := hw a
      rw [pow_succ] at h
      unfold w'
      split <;> omega
    have h := (ih w' hw').add_indicator (univ.filter fun a => 2 ^ m ≤ w a) ((2 ^ m : ℕ) : ℝ)
    convert h using 1
    ext a
    simp only [mem_filter, mem_univ, true_and, w']
    rcases lt_or_ge (w a) (2 ^ m) with h | h
    · simp [h, not_le.mpr h]
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), Nat.cast_sub h]
      ring

/-- The shift by K accounts for one extra subset. -/
lemma of_int {K : ℕ} (w : J → ℤ) (hw : ∀ a, |w a| ≤ K) :
    OccupationSum (fun a => (w a : ℝ)) (Nat.log 2 (2*K) + 2) := by
  let v (a : J) := (w a + K).toNat
  have hv (a : J) : v a < 2 ^ (Nat.log 2 (2*K) + 1) := by
    refine lt_of_le_of_lt ?_ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*K))
    have ha := (abs_le.mp (hw a)).2
    unfold v
    omega
  have h := (of_nat v hv).add_indicator univ (-(K : ℝ))
  convert h using 1
  ext a
  have ha := (abs_le.mp (hw a)).1
  have he : ((v a : ℕ) : ℤ) = w a + K := by unfold v; omega
  have he' : (v a : ℝ) = (w a : ℝ) + K := by exact_mod_cast he
  simp [he']

/-- A number of subsets independent of volume costs only an exponential
in the one-particle dimension. -/
def rankBound (n L : ℕ) := (4 * 4 ^ n) ^ L

private lemma weighted {m : ℕ} {c : Fin m → ℝ} {S : Fin m → Finset J}
    (hd : ∀ a, d a = ∑ i, if a ∈ S i then c i else 0) (f : J → ℝ) :
    ∑ i, c i * (∑ a ∈ S i, f a) = ∑ a, d a * f a := by
  simp only [hd, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_filter]
  simp

lemma test {X I : Type*} [Fintype I] (h : OccupationSum d L) (s : X → ℝ)
    (u : X → J → I → DualNumber ℝ) (e : X → J → DualNumber ℝ) (j : I)
    (hu : ∀ x a b, u x a ⬝ᵥ u x b = if a = b then 1 else 0)
    (he : ∀ x y a b, dual (s x - s y) 0 * (u x a j * u y b j) =
      (e x a - e y b) * (u x a ⬝ᵥ u y b)) :
    RealTest s (fun x => ∑ a, d a * (e x a).fst) (fun x => ∑ a, d a * (e x a).snd)
      (fun x => ∑ a, d a * (u x a j).fst ^ 2)
      (fun x => ∑ a, d a * (2 * (u x a j).fst * (u x a j).snd))
      (rankBound (Fintype.card I) L) := by
  obtain ⟨m, hm, c, S, hd⟩ := h
  have hs (i : Fin m) :
      RealTest s (fun x => c i * ∑ a ∈ S i, (e x a).fst)
        (fun x => c i * ∑ a ∈ S i, (e x a).snd)
        (fun x => c i * ∑ a ∈ S i, (u x a j).fst ^ 2)
        (fun x => c i * ∑ a ∈ S i, 2 * (u x a j).fst * (u x a j).snd)
        (4 ^ Fintype.card I) := by
    let b (a : Fin (S i).card) : J := (S i).equivFin.symm a
    have hb : Function.Injective b := Subtype.val_injective.comp (S i).equivFin.symm.injective
    have ht := Overlap.test s (fun x a => u x (b a)) (fun x a => e x (b a)) j
      (fun x a a' => by simp only [hu, hb.eq_iff]) (fun x y a a' => he x y (b a) (b a'))
    have hg (f : J → ℝ) : ∑ a, f (b a) = ∑ a ∈ S i, f a := by
      rw [← sum_coe_sort (S i) f]
      exact Fintype.sum_equiv (S i).equivFin.symm _ (fun a => f a) (fun _ => rfl)
    apply RealTest.mul_const
    convert ht using 1
    all_goals exact funext fun x => (hg _).symm
  have ht := RealTest.sum univ _ _ _ _ (fun i _ => hs i)
  rw [card_univ, Fintype.card_fin] at ht
  have hmono := Nat.pow_le_pow_right
    (show 0 < 4 * 4 ^ Fintype.card I by positivity) hm
  have hr : RealTest s (fun x => ∑ i, c i * ∑ a ∈ S i, (e x a).fst)
      (fun x => ∑ i, c i * ∑ a ∈ S i, (e x a).snd)
      (fun x => ∑ i, c i * ∑ a ∈ S i, (u x a j).fst ^ 2)
      (fun x => ∑ i, c i * ∑ a ∈ S i, 2 * (u x a j).fst * (u x a j).snd)
      (rankBound (Fintype.card I) L) := by
    obtain ⟨P, hp, hp'⟩ := ht
    exact ⟨{ P with
      rankR := P.rankR.mono hmono
      rankM := P.rankM.mono hmono
      rankS := P.rankS.mono hmono
      rankN := P.rankN.mono hmono }, hp, hp'⟩
  convert hr using 1
  all_goals exact funext fun x => (weighted hd _).symm

end OccupationSum

end Mbl.Probability
