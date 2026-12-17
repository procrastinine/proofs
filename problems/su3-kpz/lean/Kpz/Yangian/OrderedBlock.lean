import Kpz.Yangian.BlockExchange

/-!
# The ordered Yangian on finitely many factors

The product applies its last gate first. Accordingly the level-one
charge orders a larger slot before a smaller one.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped BigOperators

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {σ : Type*} [LinearOrder σ]
  (B Y : σ → Fin N → Mat ι)

def spinOn (s : Finset σ) (a : Fin N) : Mat ι := ∑ p ∈ s, B p a

def levelOneOn (G : LieAlg N) (B Y : σ → Fin N → Mat ι)
    (s : Finset σ) (a : Fin N) : Mat ι :=
  ∑ p ∈ s, (Y p a + ∑ q ∈ s with p < q, twist G (B q) (B p) a)

omit [DecidableEq ι] [LinearOrder σ] in
lemma twist_spinOn (s : Finset σ) (C : Fin N → Mat ι) (a : Fin N) :
    twist G (spinOn B s) C a = ∑ q ∈ s, twist G (B q) C a := by
  simp only [twist,spinOn, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype ι] [DecidableEq ι] in
lemma spinOn_insert {p : σ} {s : Finset σ} (hp : p ∉ s) :
    spinOn B (insert p s) = spinOn B s + B p := by
  funext a
  rw [Pi.add_apply,spinOn,spinOn,Finset.sum_insert hp,add_comm]

omit [DecidableEq ι] in
lemma levelOneOn_insert {p : σ} {s : Finset σ} (hp : ∀ j ∈ s, p < j) :
    levelOneOn G B Y (insert p s) =
      levelOneOn G B Y s + Y p + twist G (spinOn B s) (B p) := by
  have hps : p ∉ s := fun h => lt_irrefl _ (hp p h)
  have he (q : σ) (hq : q ∈ s) :
      {j ∈ insert p s | q < j} = {j ∈ s | q < j} := by
    rw [Finset.filter_insert,ite_eq_right (not_lt.mpr (hp q hq).le)]
  have h₀ : {q ∈ insert p s | p < q} = s := by
    rw [Finset.filter_insert,ite_eq_right (lt_irrefl p),Finset.filter_eq_self.mpr hp]
  funext a
  simp only [levelOneOn,Pi.add_apply,Finset.sum_insert hps,h₀,twist_spinOn]
  have h₁ := Finset.sum_congr (s₁ := s) (s₂ := s) rfl
    (fun j hj => congrArg (Y j a + ·) (Finset.sum_congr (he j hj)
      (fun k _ => (rfl : twist G (B k) (B j) a = _))))
  rw [h₁,add_comm,add_assoc]

lemma commute_levelOneOn {s : Finset σ} {M : Mat ι}
    (hb : ∀ p ∈ s, ∀ a, Commute M (B p a))
    (hy : ∀ p ∈ s, ∀ a, Commute M (Y p a)) (a : Fin N) :
    Commute M (levelOneOn G B Y s a) := by
  refine Commute.sum_right _ _ _ fun p hp => (hy p hp a).add_right ?_
  refine Commute.sum_right _ _ _ fun q hq => ?_
  refine Commute.sum_right _ _ _ fun j _ => Commute.sum_right _ _ _ fun k _ => ?_
  exact ((hb q (mem_filter.mp hq).1 k).mul_right (hb p hp j)).smul_right _

theorem BlockExchange.through {A D : Fin N → Mat ι} {U : σ → Mat ι}
    (h : ∀ p, BlockExchange G A D (B p) (Y p) (U p))
    (hb : ∀ p q, p ≠ q → ∀ a, Commute (U p) (B q a))
    (hy : ∀ p q, p ≠ q → ∀ a, Commute (U p) (Y q a))
    (ht : ∀ p q, p ≠ q → ∀ a c, Commute (B p a) (B q c))
    {l : List σ} (hl : l.Pairwise (· < ·)) :
    BlockExchange G A D (spinOn B l.toFinset) (levelOneOn G B Y l.toFinset)
      (l.map U).prod := by
  induction l with
  | nil =>
    constructor
    · intro a
      simp
    · intro a
      simp [twist,spinOn]
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp hl
    have hn (q) (hq : q ∈ l.toFinset) := hp q (List.mem_toFinset.mp hq)
    have he : p ∉ l.toFinset := fun hq => lt_irrefl _ (hn p hq)
    rw [List.toFinset_cons,levelOneOn_insert B Y hn,spinOn_insert B he,
      List.map_cons,List.prod_cons]
    refine (ih hl).join (h p) ?_ ?_ ?_ ?_ ?_
    · intro a
      refine Commute.list_prod_left _ _ fun W hw => ?_
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
      exact hb q p (hp q hq).ne' a
    · intro a
      refine Commute.list_prod_left _ _ fun W hw => ?_
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
      exact hy q p (hp q hq).ne' a
    · exact fun a => Commute.sum_right _ _ _ fun q hq => hb p q (hn q hq).ne a
    · exact commute_levelOneOn B Y (fun q hq => hb p q (hn q hq).ne)
        (fun q hq => hy p q (hn q hq).ne)
    · exact fun a c => Commute.sum_left _ _ _ fun q hq => ht q p (hn q hq).ne' a c

end Kpz.Yangian
