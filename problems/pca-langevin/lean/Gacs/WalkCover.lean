import Gacs.ToomTorus

/-!
# Covering a family of walks at different spatial and temporal resolutions

Keep only one point every `R` steps of a walk starting at `p`. Every intermediate
point belongs to the cube of radius `R` about the preceding retained point. This
gives at most `((3R)^3)^(L/R)` candidate regions, each of volume at most `54 L R²`.
The estimate uses the exact retained points and does not require a grid.
-/

namespace Gacs.Toom

def cube (R : ℕ) (p : Pt) : Finset Pt :=
  Finset.Icc (p.1-R) (p.1+R) ×ˢ
    (Finset.Icc (p.2.1-R) (p.2.1+R) ×ˢ Finset.Icc (p.2.2-R) (p.2.2+R))

theorem cube_card (R : ℕ) (p : Pt) (hR : 1 ≤ R) : (cube R p).card ≤ (3*R)^3 := by
  simp only [cube, Finset.card_product, Nat.card_Icc, Int.card_Icc]
  rw [pow_succ, pow_two, mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))

theorem reach_cube {R L : ℕ} {p : Pt} {T : Finset Pt} (h : T ∈ reach L p) (hd : L ≤ R) :
    T ⊆ cube R p := by
  intro a ha
  have hs := (reach_spread h).mono hd
  have hp : p ∈ (T : Set Pt) := self_mem_of_mem_reach h
  obtain ⟨h₁,h₂,h₃⟩ := hs a ha p hp
  obtain ⟨h₄,h₅,h₆⟩ := hs p hp a ha
  simp only [cube, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

def tubes (R : ℕ) : ℕ → Pt → Finset (Finset Pt)
  | 0, p => {cube R p}
  | k+1, p => (cube R p).biUnion fun a =>
      (tubes R k a).image (fun T => cube R p ∪ T)

theorem tubes_card {R : ℕ} (hR : 1 ≤ R) (k : ℕ) (p : Pt) :
    (tubes R k p).card ≤ ((3*R)^3)^k := by
  induction k generalizing p with
  | zero => simp [tubes]
  | succ k ih =>
    rw [tubes, pow_succ']
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun a _ =>
      Finset.card_image_le.trans (ih a)).trans ?_
    exact Nat.mul_le_mul_right _ (cube_card R p hR)

theorem tube_size {R : ℕ} (hR : 1 ≤ R) (k : ℕ) (p : Pt) {V : Finset Pt}
    (h : V ∈ tubes R k p) : V.card ≤ (k+1) * (3*R)^3 := by
  induction k generalizing p V with
  | zero =>
    simp only [tubes, Finset.mem_singleton] at h
    simpa [h] using cube_card R p hR
  | succ k ih =>
    rw [tubes] at h
    obtain ⟨a, _, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨T, ht, rfl⟩ := Finset.mem_image.mp h
    rw [Nat.succ_mul, add_comm]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (cube_card _ _ hR) (ih a ht))

theorem tubes_cover {R : ℕ} (_hR : 1 ≤ R) (k : ℕ) {p : Pt} {T : Finset Pt} {L : ℕ}
    (h : T ∈ reach L p) (hl : L ≤ (k+1)*R) : ∃ V ∈ tubes R k p, T ⊆ V := by
  induction k generalizing L p T with
  | zero => exact ⟨cube R p, by simp [tubes], reach_cube h (by simpa using hl)⟩
  | succ k ih =>
    rw [Nat.succ_mul, add_comm] at hl
    have hw := reach_mono hl h
    obtain ⟨a, A, B, ha, hb, hmem, rfl⟩ := reach_split _ _ hw
    have hs := reach_cube ha (le_refl R)
    obtain ⟨V, hv, hsub⟩ := ih hb (le_refl _)
    rw [tubes]
    exact ⟨cube R p ∪ V, Finset.mem_biUnion.mpr ⟨a, hs hmem,
      Finset.mem_image.mpr ⟨V, hv, rfl⟩⟩, Finset.union_subset_union hs hsub⟩

/-- For a resolution larger than the walk use just the bounding cube of the walk. -/
def walkCover (L R : ℕ) (p : Pt) : Finset (Finset Pt) :=
  if L < R then {cube L p} else tubes R (L/R) p

theorem walkCover_card (L : ℕ) {R : ℕ} (hR : 1 ≤ R) (p : Pt) :
    (walkCover L R p).card ≤ ((3*R)^3)^(L/R) := by
  unfold walkCover
  split
  · rw [Finset.card_singleton]
    exact Nat.succ_le_of_lt (by positivity)
  · exact tubes_card hR _ _

theorem walkCover_size {L R : ℕ} (hL : 1 ≤ L) (hR : 1 ≤ R) (p : Pt)
    {V : Finset Pt} (h : V ∈ walkCover L R p) : V.card ≤ 54 * L * R^2 := by
  unfold walkCover at h
  split at h
  · rename_i hlt
    rw [Finset.mem_singleton] at h
    rw [h]
    exact (cube_card _ _ hL).trans (by
      calc (3*L)^3 = 27*L*L^2 := by ring
           _ ≤ 54*L*R^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hlt.le 2))
  · rename_i hle
    have hi : (L/R+1)*R ≤ 2*L := by
      rw [Nat.succ_mul]
      have := Nat.div_mul_le_self L R
      omega
    exact (tube_size hR _ _ h).trans (by
      calc (L/R+1)*(3*R)^3 = 27*((L/R+1)*R)*R^2 := by ring
           _ ≤ 27*(2*L)*R^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)
           _ = _ := by ring)

theorem walkCover_covers {L R : ℕ} (hR : 1 ≤ R) {p : Pt} {T : Finset Pt}
    (h : T ∈ reach L p) : ∃ V ∈ walkCover L R p, T ⊆ V := by
  unfold walkCover
  split
  · exact ⟨cube L p, by simp, reach_cube h (le_refl L)⟩
  · apply tubes_cover hR _ h
    rw [Nat.succ_mul]
    have h₁ := Nat.mod_add_div L R
    have h₂ := Nat.mod_lt L hR
    rw [Nat.mul_comm (L/R) R]
    omega

end Gacs.Toom
