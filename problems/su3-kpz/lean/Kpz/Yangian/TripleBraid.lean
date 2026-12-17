import Kpz.Yangian.TripleLegs
import Kpz.Yangian.TripleCenters

/-!
# Consistency of three interchanges

For three distinct velocities both products of interchanges agree up
to a phase for all but finitely many common scales. No regularity or
normalization of the chosen interchanges is assumed. Hence the induced
conjugations agree exactly.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

open Kpz.Profile.Cut


namespace Triple

variable [Nonempty α] [Nonempty β] [Nonempty γ]

omit [Nonempty α] in
lemma unit_product {X Y : Mat α} (hx : Xᴴ * X = 1) (hy : Yᴴ * Y = 1) :
    (X*Y)ᴴ * (X*Y) = 1 := by
  rw [conjTranspose_mul,mul_assoc,← mul_assoc Xᴴ,hx,one_mul,hy]

lemma phase {X Y : Mat α} (hx : Xᴴ * X = 1) (hy : Yᴴ * Y = 1)
    (he : ∃ z : ℂ, Yᴴ * X = z • 1) : ∃ z : ℂ, ‖z‖ = 1 ∧ X = z • Y := by
  obtain ⟨z,hz⟩ := he
  have hxy : X = z • Y := by
    rw [← mul_one Y, ← mul_smul_comm, ← hz, ← mul_assoc,mul_eq_one_comm.mp hy,one_mul]
  have h := congrArg ntr (mul_eq_one_comm.mp hx)
  rw [hxy,conjTranspose_smul,smul_mul_assoc,mul_smul_comm,mul_eq_one_comm.mp hy,
    ntr_smul,ntr_smul,ntr_one,mul_one,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  have hn : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
  exact ⟨z,by nlinarith [norm_nonneg z],hxy⟩

omit [Nonempty α] in
lemma differ {M N : Mat α} {D E : PairM α δ} (hn : Nᴴ*N = 1)
    (hm : auxHom α δ M * D = E * auxHom α δ M)
    (he : auxHom α δ N * D = E * auxHom α δ N) :
    Commute (auxHom α δ (Nᴴ*M)) D := by
  have hl : auxHom α δ Nᴴ * auxHom α δ N = 1 := by rw [← map_mul,hn,map_one]
  have hr : auxHom α δ N * auxHom α δ Nᴴ = 1 := mul_eq_one_comm.mp hl
  have h₁ : auxHom α δ Nᴴ * E = D * auxHom α δ Nᴴ := by
    have ht := congrArg (fun X => auxHom α δ Nᴴ * X * auxHom α δ Nᴴ) he
    rw [← mul_assoc,hl,one_mul,mul_assoc _ (E*_),
      mul_assoc E,hr,mul_one] at ht
    exact ht.symm
  unfold Commute SemiconjBy
  rw [map_mul,mul_assoc,hm,← mul_assoc,h₁,mul_assoc]

def Agrees (M : PairM α β) (N : PairM α γ) (L : PairM β γ) : Prop :=
  let X := firstTwo α β γ M
  let Y := left α β γ N
  let Z := right α β γ L
  ∃ z : ℂ, ‖z‖ = 1 ∧ X*Y*Z = z • (Z*Y*X)

omit [Nonempty α] [Nonempty β] [Nonempty γ] in
lemma units {M : PairM α β} {N : PairM α γ} {L : PairM β γ}
    (hm : Mᴴ*M=1) (hn : Nᴴ*N=1) (hl : Lᴴ*L=1) :
    let X := firstTwo α β γ M
    let Y := left α β γ N
    let Z := right α β γ L
    (X*Y*Z)ᴴ*(X*Y*Z) = 1 ∧ (Z*Y*X)ᴴ*(Z*Y*X) = 1 := by
  have ha : (firstTwo α β γ M)ᴴ * firstTwo α β γ M = 1 := by
    rw [firstTwo,conjTranspose_auxHom,← map_mul,hm,map_one]
  have hb : (left α β γ N)ᴴ * left α β γ N = 1 := by rw [left_adj,← map_mul,hn,map_one]
  have hc : (right α β γ L)ᴴ * right α β γ L = 1 := by rw [right_adj,← map_mul,hl,map_one]
  exact ⟨unit_product (unit_product ha hb) hc,unit_product (unit_product hc hb) ha⟩

variable {A : ℝ → PairM α δ} {B : ℝ → PairM β δ} {C : ℝ → PairM γ δ}
  {r s t : ℝ}

theorem braid (ma : Monic A) (mb : Monic B) (mc : Monic C)
    (ha : ScalarComm (entries A)) (hb : ScalarComm (entries B))
    (hc : ScalarComm (entries C)) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    ∀ᶠ u : ℝ in cofinite, ∀ (M : PairM α β) (N : PairM α γ) (L : PairM β γ),
      Mᴴ*M=1 → Nᴴ*N=1 → Lᴴ*L=1 →
      (∀ z, exchange M (A (u*r+z)) (B (u*s+z))) →
      (∀ z, exchange N (A (u*r+z)) (C (u*t+z))) →
      (∀ z, exchange L (B (u*s+z)) (C (u*t+z))) → Agrees M N L := by
  have hg := scalar (ma.map (one α β γ δ)) (mb.map (two α β γ δ))
    (mc.map (three α β γ δ)) hrs hrt hst (by
      intro X h₁ h₂ h₃
      apply joint (exclusive_simple ha hb) hc X _ h₃
      rintro (i|j)
      · exact h₁ i
      · exact h₂ j)
  filter_upwards [hg] with u hu M N L hm hn hl h₁ h₂ h₃
  obtain ⟨hp,hq⟩ := units hm hn hl
  refine phase hp hq (hu _ fun z => ?_)
  have h := cross (h₁ z) (h₂ z) (h₃ z)
  exact differ hq h.1 h.2

end Triple
end Kpz.Yangian.Mixed
