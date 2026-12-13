module

public import Monitored.OneAnnulus

/-!
# Nearest-neighbour gates and a fixed number of measurements

A list alternates rows of occupied gate locations and unmeasured
sites. A barrier is a labelling of all the row vertices which is
constant across every occupied bond and gives the two ends opposite
labels. This uses undirected connectivity.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

open Filter Topology

def circle (n : ℕ) (hn : 0 < n) : Distance ℕ where
  δ x y :=
    let a := x % n
    let b := y % n
    min (a-b + (b-a)) (n-(a-b + (b-a)))
  refl x := by simp
  symm x y := by dsimp; rw [add_comm]
  tri x y z := by
    have hx := Nat.mod_lt x hn
    have hy := Nat.mod_lt y hn
    have hz := Nat.mod_lt z hn
    dsimp
    omega

theorem multiplicity (n : ℕ) (hn : 0 < n) :
    Decay.multiplicity (circle n hn).δ (range n) 4 := by
  intro x hx i
  have h : (range n).filter (fun y => (circle n hn).δ x y = i) ⊆
      {x+i,x-i,x+(n-i),x-(n-i)} := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have hx' := mem_range.mp hx
    have hy' := mem_range.mp hy
    simp only [circle,Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at he
    simp only [mem_insert,mem_singleton]
    omega
  apply (card_le_card h).trans
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (by simp)))))

abbrev Labels := ℕ → Bool

def gateConstraint (n : ℕ) (g : Finset ℕ) (a : Labels) :=
  ∀ i ∈ g, a i = a ((i+1)%n)

def wireConstraint (v : Finset ℕ) (a b : Labels) := ∀ i ∈ v, a i = b i

def barrier (n : ℕ) : Labels → Config ℕ → Prop
  | a, [] => ∀ i < n, a i = true
  | _, [_] => False
  | a, g::v::x => gateConstraint n g a ∧ ∃ b, wireConstraint v a b ∧ barrier n b x

def spans (n : ℕ) (x : Config ℕ) := ¬barrier n (fun _ => false) x

def crossing (n : ℕ) (x : Config ℕ) := flag (spans n x)

theorem crossing_bound (n : ℕ) (x : Config ℕ) : |crossing n x| ≤ 1 := by
  rw [crossing, abs_of_nonneg (flag_nonneg _)]
  exact flag_le _

theorem all_true (n : ℕ) (x : Config ℕ) {k : ℕ} (h : x.length = 2*k) :
    barrier n (fun _ => true) x := by
  induction k generalizing x with
  | zero => simp at h; simp [h, barrier]
  | succ k ih =>
    match x with
    | [] => simp at h
    | [_] => simp at h; omega
    | g::v::x =>
      exact ⟨fun _ _ => rfl,fun _ => true,fun _ _ => rfl,ih x (by simp at h; omega)⟩

/-- The occupied gate bonds include collisions among the k draws.
The index m counts unmeasured sites. -/
def exactLaw (n k m : ℕ) : ℕ → (Config ℕ → ℝ) → ℝ
  | 0, f => f []
  | t+1, f => drawings (range n) (List.replicate k (1 / (n:ℝ))) fun g =>
      level (range n) (fun v => exactLaw n k m t (fun x => f (g::v::x))) m

def independentLaw (n k m : ℕ) : ℕ → (Config ℕ → ℝ) → ℝ
  | 0, f => f []
  | t+1, f => independent (range n) (1-(1-1/(n:ℝ))^k) fun g =>
      independent (range n) (m/(n:ℝ)) fun v =>
        independentLaw n k m t (fun x => f (g::v::x))

def survival (n k m t : ℕ) := exactLaw n k m t (crossing n)

def bernoulliSurvival (n k m t : ℕ) := independentLaw n k m t (crossing n)

theorem budgets {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) (k t : ℕ) :
    ∃ L : List (Layer (range n)), L.length = 2*t ∧
      ∀ f, scheduled L f = exactLaw n k m t f ∧ product L f = independentLaw n k m t f := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : (range n).card = n-2+2 := by rw [card_range]; omega
  have hcast : ((n-2:ℕ):ℝ) + 2 = n := by exact_mod_cast (by omega : n-2+2=n)
  obtain ⟨g,hg,hg'⟩ := Layer.exact_gates hs (List.replicate k (1/(n:ℝ))) (by
    intro b hb
    have he := (List.mem_replicate.mp hb).2
    rw [he, hcast]
    exact ⟨by positivity,by field_simp; exact le_rfl⟩)
  obtain ⟨v,hv,hv'⟩ := Layer.exact_measurement hs (by omega : m ≤ n-2+2)
    (show (0:ℝ) ≤ m/(n:ℝ) by positivity)
    (by rw [div_le_iff₀ hp, one_mul]; exact_mod_cast hm) (by rw [hcast]; field_simp)
  have hq : g.p = 1-(1-1/(n:ℝ))^k := by simp [hg,density]
  induction t with
  | zero => exact ⟨[],rfl,fun _ => ⟨rfl,rfl⟩⟩
  | succ t ih =>
    obtain ⟨L,hL,hf⟩ := ih
    refine ⟨g::v::L,by simp; omega,fun f => ⟨?_,?_⟩⟩
    · simp only [scheduled, hg', hv', exactLaw, fun f => (hf f).1]
    · simp only [product, hq, hv, independentLaw, fun f => (hf f).2]

/-- The only percolation assumption is a one-annulus upper bound
under independent bonds, allowing arbitrary settings outside it. -/
def armTest (n k m t : ℕ) (a : Scales) (hn : 0 < n) :=
  ∀ i : ℕ × (ℕ × ℕ), i.1 < Nat.log a.B n → i.2.1 < 2*t → i.2.2 < n →
    independentLaw n k m t (annulus (circle n hn) a (range n) (2*t) (crossing n) i)
      ≤ 1 / a.β

theorem compare (a : Scales) (K : ℕ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (k m t : ℕ), m ≤ n → t ≤ K*n →
      armTest n k m t a hn →
      |survival n k m t - bernoulliSurvival n k m t| ≤ a.decay.bound 4 (2*K) n := by
  filter_upwards [a.compare (E := ℕ) 4 (show 0 < 2*K by omega), eventually_ge_atTop 2]
    with n hc hsize
  intro hn k m t hm ht ha
  obtain ⟨L,hL,h⟩ := budgets hsize hm k t
  rw [survival, bernoulliSurvival, ← (h _).1, ← (h _).2]
  refine hc _ (card_range _) _ (multiplicity n hn) L
    (by rw [hL, mul_assoc]; omega) _ (crossing_bound n) ?_
  intro i hi hj hk
  rw [card_range] at hi
  rw [hL] at hj
  rw [(h _).2, hL]
  exact ha i hi hj (mem_range.mp hk)

theorem equivalent (a : Scales) (K : ℕ) (hK : 0 < K) (k m t : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, ∃ hn : 0 < n, m n ≤ n ∧ t n ≤ K*n ∧
      armTest n (k n) (m n) (t n) a hn) :
    Tendsto (fun n => survival n (k n) (m n) (t n) -
      bernoulliSurvival n (k n) (m n) (t n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (a.decay.bound_limit 4 (2*K)) (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [compare a K hK,h] with n hc ha
  obtain ⟨hn,hm,ht,htest⟩ := ha
  exact hc hn _ _ _ hm ht htest

end Cylinder

end Monitored.Row
