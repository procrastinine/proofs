import Kpz.Profile.ScatterRectangular

/-!
# Exchanging two ordered products

A local intertwiner exchanges its two factors and commutes with every
spectator. Multiplying the intertwiners in the order of adjacent
transpositions then exchanges the entire left and right lists. The
proof keeps the order of operators in each list unchanged.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Kpz.Profile.Scatter

variable {α β A : Type} [Monoid A]

lemma commute_word {U : A} {W : α → A} {L : List α}
    (h : ∀ i ∈ L, Commute U (W i)) : Commute U (L.map W).prod := by
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact h i hi

lemma zip_words (X Y : α → A) (h : ∀ i j, i ≠ j → Commute (X i) (Y j))
    {L : List α} (hl : L.Nodup) :
    (L.map X).prod * (L.map Y).prod = (L.map fun i => X i * Y i).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hl
    have hc : Commute (Y i) (L.map X).prod := commute_word fun j hj =>
      (h j i (fun e => hn (e ▸ hj))).symm
    simp only [List.map_cons, List.prod_cons, ← ih ht]
    rw [mul_assoc, ← mul_assoc (L.map X).prod, ← hc.eq]
    simp only [mul_assoc]

lemma intertwine_word {X Y : β → A} {U : A} (h : ∀ i, U * X i = Y i * U) (L : List β) :
    U * (L.map X).prod = (L.map Y).prod * U := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc, h,
      mul_assoc, ih, mul_assoc]

structure ExchangeSystem (W : α → A) (V : α → α → A) : Prop where
  swap : ∀ i j, i ≠ j → V i j * (W i * W j) = (W j * W i) * V i j
  spectator : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → Commute (V i j) (W k)

namespace ExchangeSystem

variable {W : α → A} {V : α → α → A} (H : ExchangeSystem W V)
  {L M : List α} {i j k : α}

def across (V : α → α → A) (i : α) (M : List α) : A :=
  (M.map (V i)).reverse.prod

def crossing (V : α → α → A) (L M : List α) : A :=
  (L.map fun i => across V i M).prod

lemma across_cons (V : α → α → A) (i j : α) (M : List α) :
    across V i (j :: M) = across V i M * V i j := by
  simp [across]

include H

lemma across_spectator (hi : i ∉ M) (hk : k ≠ i) (hM : k ∉ M) :
    Commute (across V i M) (W k) := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
  exact H.spectator i j k (fun e => hi (e.symm ▸ hj)) hk (fun e => hM (e.symm ▸ hj))

lemma across_swap (hi : i ∉ M) (hm : M.Nodup) :
    across V i M * (W i * (M.map W).prod) = ((M.map W).prod * W i) * across V i M := by
  induction M with
  | nil => simp [across]
  | cons j M ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hm
    obtain ⟨hne, hn⟩ := not_or.mp (fun e => hi (List.mem_cons.mpr e))
    have hc : Commute (V i j) (M.map W).prod :=
      commute_word fun k hk => H.spectator i j k hne (fun e => hn (e ▸ hk))
        (fun e => hj (e ▸ hk))
    have hv := H.across_spectator hn (Ne.symm hne) hj
    rw [across_cons, List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (W i),
      ← mul_assoc (V i j), H.swap i j hne, mul_assoc (W j * W i), hc.eq]
    simp only [mul_assoc]
    rw [← mul_assoc (W i), ← mul_assoc, hv.eq, mul_assoc (W j), ← mul_assoc (across V i M),
      ih hn ht]
    simp only [mul_assoc]

lemma crossing_spectator (hl : (L ++ M).Nodup) (hk : k ∉ L ++ M) :
    Commute (crossing V L M) (W k) := by
  simp only [List.mem_append, not_or] at hk
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact H.across_spectator (fun hm => (List.nodup_append.mp hl).2.2 i hi i hm rfl)
    (fun e => hk.1 (e.symm ▸ hi)) hk.2

theorem swap_lists (hl : (L ++ M).Nodup) :
    crossing V L M * ((L.map W).prod * (M.map W).prod) =
      ((M.map W).prod * (L.map W).prod) * crossing V L M := by
  induction L with
  | nil => simp [crossing]
  | cons i L ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have h₀ := H.crossing_spectator ht hi
    obtain ⟨hiL, hiM⟩ := not_or.mp (fun e => hi (List.mem_append.mpr e))
    have h₁ : Commute (across V i M) (L.map W).prod := by
      refine commute_word fun j hj => H.across_spectator hiM (fun e => hiL (e ▸ hj)) ?_
      exact fun hm => (List.nodup_append.mp ht).2.2 j hj j hm rfl
    change across V i M * crossing V L M * (W i * (L.map W).prod * (M.map W).prod) =
      ((M.map W).prod * (W i * (L.map W).prod)) * (across V i M * crossing V L M)
    rw [mul_assoc, mul_assoc (W i), ← mul_assoc (crossing V L M), h₀.eq,
      mul_assoc (W i), ih ht]
    simp only [mul_assoc]
    rw [← mul_assoc (W i), ← mul_assoc, H.across_swap hiM (List.nodup_append.mp ht).2.1]
    simp only [mul_assoc]
    rw [← mul_assoc (across V i M), h₁.eq, mul_assoc]

end ExchangeSystem

end Kpz.Profile.Scatter
