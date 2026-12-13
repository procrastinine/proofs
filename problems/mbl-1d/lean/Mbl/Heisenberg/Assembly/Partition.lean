module

public import Mbl.Heisenberg.Assembly.Overlap

/-!
# Partitions of sites and nearest-neighbor bonds

For the first rotation the sites split into unrotated intervals and
cut interiors. The bonds touching a cut include both boundary bonds.
For the second rotation the same sites split into active cores and
middle spins.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {A : Type*} [AddCommMonoid A] {b : Grid}

private lemma telescope (p : ℤ → ℤ) (n : ℕ)
    (hp : ∀ k ∈ Icc (1:ℤ) n, p (k-1) ≤ p k) (f : ℤ → A) :
    p 0 ≤ p n ∧
      ∑ z ∈ Ioc (p 0) (p n), f z =
        ∑ k ∈ Icc (1:ℤ) n, ∑ z ∈ Ioc (p (k-1)) (p k), f z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hp ⊢
    have he : Icc (1:ℤ) ((n:ℤ)+1) = insert ((n:ℤ)+1) (Icc (1:ℤ) n) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have hn := hp (n+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    rw [add_sub_cancel_right] at hn
    obtain ⟨hl,hs⟩ := ih (fun k hk => hp k (by rw [he]; exact mem_insert_of_mem hk))
    refine ⟨hl.trans hn,?_⟩
    rw [he,sum_insert (by simp),add_sub_cancel_right,add_comm (_ : A),← hs,
      ← sum_union (Ioc_disjoint_Ioc.mpr (by omega)),Ioc_union_Ioc_eq_Ioc hl hn]

private lemma split_sum (x y z : ℤ) (hx : x ≤ y) (hy : y ≤ z) (f : ℤ → A) :
    ∑ i ∈ Ioc x z, f i = (∑ i ∈ Ioc x y, f i) + ∑ i ∈ Ioc y z, f i := by
  rw [← sum_union (Ioc_disjoint_Ioc.mpr (by omega)),Ioc_union_Ioc_eq_Ioc hx hy]

def edges (S : Finset ℤ) := S.filter fun i => i+1 ∈ S

lemma edges_Icc (x y : ℤ) : edges (Icc x y) = Ioc (x-1) (y-1) := by
  ext i
  simp only [edges,mem_filter,mem_Icc,mem_Ioc]
  omega

lemma edges_volume : edges b.volume = Ioc b.x (b.right-1) := by
  ext i
  simp only [edges,mem_filter,Grid.mem_volume,mem_Ioc]
  omega

variable (w : Windows b) (σ : w.Choice)

def cutSites (k : ℤ) := if k < b.n then (w.cut k (σ k)).sites else ∅
def strip (k : ℤ) := if k < b.n then (w.cut k (σ k)).strip else ∅

private def mark (d e : ℤ) (k : ℤ) : ℤ :=
  if k < 1 then b.x else if k < b.n then (w.cut k (σ k)).a + d else b.right - e

private lemma previous (d e k : ℤ) (hk : k ∈ b.cells) :
    w.mark σ d e (k-1) =
      if 1 < k then (w.cut (k-1) (σ (k-1))).a + d else b.x := by
  have hn := b.mem_cells.mp hk
  rw [mark]
  split_ifs <;> omega

private lemma current (d e k : ℤ) (hk : k ∈ b.cells) :
    w.mark σ d e k =
      if k < b.n then (w.cut k (σ k)).a + d else b.right-e := by
  rw [mark,ite_eq_right (not_lt.mpr (b.mem_cells.mp hk).1)]

private lemma partition (d e : ℤ) (f : ℤ → A) (g : ℤ → A)
    (h : ∀ k ∈ b.cells, w.mark σ d e (k-1) ≤ w.mark σ d e k ∧
      ∑ z ∈ Ioc (w.mark σ d e (k-1)) (w.mark σ d e k), f z = g k) :
    ∑ z ∈ Ioc b.x (b.right-e), f z = ∑ k ∈ b.cells, g k := by
  have hs := (telescope (w.mark σ d e) b.n (fun k hk => (h k hk).1) f).2
  have hz : w.mark σ d e 0 = b.x := by simp [mark]
  have hn : w.mark σ d e b.n = b.right-e := by
    rw [w.current σ _ _ _ (b.mem_cells.mpr ⟨by exact_mod_cast b.npos,le_rfl⟩),ite_eq_right (lt_irrefl _)]
  rw [hz,hn] at hs
  exact hs.trans (sum_congr rfl (fun k hk => (h k hk).2))

private lemma free_bounds (k : ℤ) (hk : k ∈ b.cells) :
    (if 1 < k then (w.cut (k-1) (σ (k-1))).a + 3*w.m else b.x) ≤ b.x + b.B*(k-1) ∧
    b.x + b.B*(k-1) < (if k < b.n then (w.cut k (σ k)).a else b.right) := by
  have hn := b.mem_cells.mp hk
  have hp := w.previous_bound k (σ (k-1))
  have hc := w.cut_bounds k (σ k)
  have hl := w.left_bounds k hk (σ (k-1))
  have hr := w.right_bounds k hk (σ k)
  rw [rightEnd] at hr
  split_ifs at * <;> omega

theorem sum_old (f : ℤ → A) :
    ∑ z ∈ b.volume, f z =
      ∑ k ∈ b.cells, ((∑ z ∈ w.free σ k, f z) + ∑ z ∈ w.cutSites σ k, f z) := by
  rw [Grid.volume,← sub_zero b.right]
  apply w.partition σ (3*w.m) 0
  intro k hk
  have hb := w.free_bounds σ k hk
  rw [w.previous σ _ _ k hk,w.current σ _ _ k hk,sub_zero,free,untouched,cutSites]
  have he : (if 1 < k then (w.cut (k-1) (σ (k-1))).a+3*w.m+1 else b.x+1) =
      (if 1 < k then (w.cut (k-1) (σ (k-1))).a+3*w.m else b.x) + 1 := by
    split <;> rfl
  have eq (x y : ℤ) : Icc (x+1) y = Ioc x y := by
    ext i
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [he,eq]
  by_cases hl : k < b.n
  · simp only [ite_eq_left hl,Cut.sites,cut_width] at hb ⊢
    exact ⟨by omega,split_sum _ _ _ (by omega) (by omega) f⟩
  · simp only [ite_eq_right hl,sum_empty,add_zero] at hb ⊢
    exact ⟨by omega,trivial⟩

theorem sum_edges (f : ℤ → A) :
    ∑ z ∈ edges b.volume, f z =
      ∑ k ∈ b.cells, ((∑ z ∈ edges (w.free σ k), f z) + ∑ z ∈ edges (w.strip σ k), f z) := by
  rw [edges_volume]
  apply w.partition σ (3*w.m) 1
  intro k hk
  have hb := w.free_bounds σ k hk
  rw [w.previous σ _ _ k hk,w.current σ _ _ k hk,free,untouched,strip,edges_Icc]
  have he : (if 1 < k then (w.cut (k-1) (σ (k-1))).a+3*w.m+1 else b.x+1) - 1 =
      (if 1 < k then (w.cut (k-1) (σ (k-1))).a+3*w.m else b.x) := by
    split <;> omega
  rw [he]
  by_cases hl : k < b.n
  · simp only [ite_eq_left hl,Cut.strip,cut_width,edges_Icc,add_sub_cancel_right] at hb ⊢
    exact ⟨by omega,split_sum _ _ _ (by omega) (by omega) f⟩
  · have hz : edges ∅ = ∅ := by simp [edges]
    simp only [ite_eq_right hl,hz,sum_empty,add_zero] at hb ⊢
    exact ⟨by omega,trivial⟩

theorem sum_new (f : ℤ → A) :
    ∑ z ∈ b.volume, f z =
      ∑ k ∈ b.cells, ((∑ z ∈ w.interior σ k, f z) + ∑ z ∈ w.middle k (σ k), f z) := by
  rw [Grid.volume,← sub_zero b.right]
  apply w.partition σ (2*w.m) 0
  intro k hk
  have hl := w.left_bounds k hk (σ (k-1))
  have hr := w.right_bounds k hk (σ k)
  rw [w.previous σ _ _ k hk,w.current σ _ _ k hk,sub_zero,interior,core,middle]
  rw [← leftEnd]
  by_cases h : k < b.n
  · simp only [rightEnd,ite_eq_left h,Cut.mid,cut_width] at hr ⊢
    exact ⟨by omega,split_sum _ _ _ (by omega) (by omega) f⟩
  · simp only [rightEnd,ite_eq_right h,sum_empty,add_zero] at hr ⊢
    exact ⟨by omega,trivial⟩

theorem cover (z : ℤ) (hz : z ∈ b.volume) :
    ∃ k ∈ b.cells, z ∈ w.interior σ k ∨ z ∈ w.middle k (σ k) := by
  by_contra! h
  have he := w.sum_new σ (fun q => if z = q then (1:ℕ) else 0)
  rw [sum_eq_zero (s := b.cells) (fun k hk => by
    simp [sum_ite_eq,(h k hk).1,(h k hk).2])] at he
  simp [sum_ite_eq,hz] at he

end Mbl.Heisenberg.Rotation.Windows
