module

public import Mbl.Probability.Jet

/-!
# Mixed product rules indexed by finite sets

Distributing distinct derivative labels among factors gives the same sum
in every order of evaluation. We use this to differentiate the eigenvalue
equation and pair it with another state.
-/

@[expose] public section

open Finset

namespace Mbl.Probability.Jet

variable {α R : Type*} [DecidableEq α] [AddCommMonoid R]

/-- Sum over all ways to split S into two disjoint parts. -/
def pair (F : Finset α → Finset α → R) (S : Finset α) : R :=
  ∑ T ∈ S.powerset, F T (S \ T)

@[simp] lemma pair_empty (F : Finset α → Finset α → R) : pair F ∅ = F ∅ ∅ := by
  simp [pair]

lemma pair_congr {S : Finset α} {F G : Finset α → Finset α → R}
    (h : ∀ T ⊆ S, ∀ U ⊆ S, F T U = G T U) : pair F S = pair G S := by
  exact sum_congr rfl fun T hT => h T (mem_powerset.mp hT) _ sdiff_subset

lemma pair_sub {G : Type*} [AddCommGroup G] (F H : Finset α → Finset α → G) (S : Finset α) :
    pair F S - pair H S = pair (fun T U => F T U - H T U) S :=
  (sum_sub_distrib ..).symm

lemma pair_mul {G : Type*} [Semiring G] (c : G) (F : Finset α → Finset α → G)
    (S : Finset α) : c * pair F S = pair (fun T U => c * F T U) S :=
  mul_sum ..

lemma pair_insert {i : α} {S : Finset α} (hi : i ∉ S) (F : Finset α → Finset α → R) :
    pair F (insert i S) = pair (fun T U => F (insert i T) U) S +
      pair (fun T U => F T (insert i U)) S := by
  simp only [pair, sum_powerset_insert hi, insert_sdiff_insert, sdiff_insert_of_notMem hi]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  rw [insert_sdiff_of_notMem _ (show i ∉ T from fun h => hi ((mem_powerset.mp hT) h))]

lemma flip (S : Finset α) (F : Finset α → Finset α → R) :
    pair F S = pair (fun U T => F T U) S := by
  have k (T : Finset α) : S \ T ∈ S.powerset := mem_powerset.mpr sdiff_subset
  exact sum_bij' (fun T _ => S \ T) (fun T _ => S \ T) (fun T _ => k T) (fun T _ => k T)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => by rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)])

lemma swap (S : Finset α) (F : Finset α → Finset α → Finset α → R) :
    pair (fun A BC => pair (F A) BC) S =
      pair (fun B AC => pair (fun A C => F A B C) AC) S := by
  let W : Finset ((_ : Finset α) × Finset α) :=
    S.powerset.sigma (fun A => (S \ A).powerset)
  let p := fun z : (_ : Finset α) × Finset α => Sigma.mk (β := fun _ => Finset α) z.2 z.1
  have hp (z : (_ : Finset α) × Finset α) (hz : z ∈ W) : p z ∈ W := by
    rcases mem_sigma.mp hz with ⟨h₁,h₂⟩
    have ha := mem_powerset.mp h₁
    have hb := mem_powerset.mp h₂
    refine mem_sigma.mpr ⟨mem_powerset.mpr (Subset.trans hb sdiff_subset),
      mem_powerset.mpr ?_⟩
    exact fun i hi => mem_sdiff.mpr ⟨ha hi, fun hi' => (mem_sdiff.mp (hb hi')).2 hi⟩
  simp only [pair]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun z _ => p z) (fun z _ => p z) hp hp (fun _ _ => rfl)
    (fun _ _ => rfl) ?_
  intro z _
  dsimp only [p]
  rw [sdiff_sdiff_comm]

lemma assoc (S : Finset α) (F : Finset α → Finset α → Finset α → R) :
    pair (fun AB C => pair (fun A B => F A B C) AB) S =
      pair (fun A BC => pair (F A) BC) S := by
  rw [flip, swap S (fun C A B => F A B C)]
  unfold pair
  refine sum_congr rfl fun T _ => ?_
  exact flip (S \ T) (fun C B => F T B C)

lemma four (S : Finset α)
    (F : Finset α → Finset α → Finset α → Finset α → R) :
    pair (fun AB CD => pair (fun A B => pair (F A B) CD) AB) S =
      pair (fun AC BD => pair (fun A C => pair (fun B D => F A B C D) BD) AC) S := by
  rw [assoc S (fun A B CD => pair (F A B) CD),
    assoc S (fun A C BD => pair (fun B D => F A B C D) BD)]
  unfold pair
  refine sum_congr rfl fun T _ => ?_
  exact swap (S \ T) (F T)

lemma pair_right_zero (S : Finset α) (f : Finset α → R) :
    pair (fun T U => if U = ∅ then f T else 0) S = f S := by
  rw [flip]
  simp [pair]

lemma pair_left_zero (S : Finset α) (f : Finset α → R) :
    pair (fun T U => if T = ∅ then f U else 0) S = f S := by
  simp [pair]

end Mbl.Probability.Jet
