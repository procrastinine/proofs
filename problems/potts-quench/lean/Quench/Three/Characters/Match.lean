module

public import Quench.Three.Characters.Labels

/-!
# Assigning a unique pair of chiral labels to each low-lying level

On a finite ring the assignment uses a fixed window in the scaled
energy and exact equality of the scaled momentum. The error inside
each such window tends to zero uniformly over all matching lines.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open FourPhase Spectral Real

variable {n : ℕ} {a b : Label} {r p ε x : ℝ} {s : Prop}

def Label.Matches (a : Label) (r p : ℝ) := |r-a.rate| ≤ 1/20 ∧ p = a.momentum

def Label.Neutral (a : Label) := a.family = 0 ∨ a.family = 1

theorem Label.Matches.unique (ha : a.Matches r p) (hb : b.Matches r p) : a = b := by
  apply a.isolated b _ (ha.2.symm.trans hb.2)
  refine abs_le.mpr ?_
  have ha' := abs_le.mp ha.1
  have hb' := abs_le.mp hb.1
  constructor <;> linarith

theorem offset_label (h : Offset s x) :
    ∃ i : Index, x = rho i + 1/30 ∧ (s ↔ i = 0 ∨ i = 1) := by
  rcases h with ⟨h,rfl|rfl⟩ | ⟨h,rfl|rfl⟩
  · exact ⟨0,by norm_num [rho,number],by simp [h]⟩
  · exact ⟨1,by norm_num [rho,number],by simp [h]⟩
  · exact ⟨2,by norm_num [rho,number],by simp [h]⟩
  exact ⟨3,by norm_num [rho,number],by simp [h]⟩

theorem level_label {L : Level n} (h : JointApprox L ε) :
    ∃ a : Label, |n*L.rate normalization-a.rate| ≤ ε ∧
      n*L.momentum = a.momentum ∧ (L.Neutral ↔ a.Neutral) := by
  obtain ⟨x,hx,m,k,hr,hp⟩ := h
  obtain ⟨i,rfl,hi⟩ := offset_label hx
  refine ⟨⟨i,m,k⟩,by rw [Label.rate_eq];exact hr,?_,hi⟩
  simpa [Label.momentum,Label.spin]

theorem uniform_site (D : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine Colour (finRotate n),
      n*L.rate normalization ≤ D → ∃ a : Label,
        |n*L.rate normalization-a.rate| ≤ ε ∧ n*L.momentum = a.momentum := by
  filter_upwards [uniform_joint D hε] with n hn
  intro L hL
  obtain ⟨K,hK,hm⟩ := same_level L
  have hr : K.rate normalization = L.rate normalization := by
    rw [calibrated.rate_eq,calibrated.rate_eq,hK]
  rw [← hr] at hL
  obtain ⟨a,ha,hp,_⟩ := level_label (hn K hL)
  rw [hr] at ha
  rw [hm] at hp
  exact ⟨a,ha,hp⟩

theorem Label.matching_near (a : Label) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine Colour (finRotate n),
      a.Matches (n*L.rate normalization) (n*L.momentum) →
        |n*L.rate normalization-a.rate| ≤ ε := by
  filter_upwards [uniform_site (a.rate+1) (lt_min hε (by norm_num : (0:ℝ) < 1/20))] with n hn
  intro L hL
  obtain ⟨b,hb,hp⟩ := hn L (by linarith [(abs_le.mp hL.1).2])
  rw [hL.unique (b := b) ⟨hb.trans (min_le_right _ _),hp⟩]
  exact hb.trans (min_le_left _ _)

theorem Label.matching_sector (a : Label) :
    ∀ᶠ n : ℕ in atTop, ∀ L : Level n,
      a.Matches (n*L.rate normalization) (n*L.momentum) → (L.Neutral ↔ a.Neutral) := by
  filter_upwards [uniform_joint (a.rate+1) (by norm_num : (0:ℝ) < 1/20)] with n hn
  intro L hL
  obtain ⟨b,hb,hp,hs⟩ := level_label (hn L (by linarith [(abs_le.mp hL.1).2]))
  rw [hL.unique (b := b) ⟨hb,hp⟩]
  exact hs

end Quench.Potts.Three.Modular
end
