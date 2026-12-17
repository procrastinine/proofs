import Kpz.Yangian.DiagramDescent

/-!
# The possible lengths on an edge

Adjacent simple roots have integral Cartan entries. Positivity in
a common open chamber excludes two entries of absolute value at
least two. It also excludes any entry of absolute value four or
larger.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

variable {p q k l : K} {u w : I → ℝ}

def node (D : SimpleRoots R K) (i : K) : I → ℝ := R.rootWeight (D.α i)

def sq (D : SimpleRoots R K) (i : K) : ℝ := D.node i ⬝ᵥ D.node i

def Edge (D : SimpleRoots R K) (i j : K) : Prop := D.node i ⬝ᵥ D.node j < 0

def Thin (D : SimpleRoots R K) (i j : K) : Prop :=
  D.sq i = D.sq j ∧ 2 * (D.node i ⬝ᵥ D.node j) = -D.sq i

/-- The longer root is listed first on a multiple edge. -/
def Multiple (D : SimpleRoots R K) (i j : K) : Prop :=
  (D.sq i = 2 * D.sq j ∨ D.sq i = 3 * D.sq j) ∧
  2 * (D.node i ⬝ᵥ D.node j) = -D.sq i

lemma sq_pos (D : SimpleRoots R K) (i : K) : 0 < D.sq i := R.root_length (D.α i)

lemma node_obtuse (D : SimpleRoots R K) (h : i ≠ j) : D.node i ⬝ᵥ D.node j ≤ 0 :=
  D.obtuse i j h

lemma Edge.symm (h : D.Edge i j) : D.Edge j i := by
  unfold Edge at *
  rwa [dotProduct_comm]

lemma Edge.ne (h : D.Edge i j) : i ≠ j := by
  rintro rfl
  exact (D.sq_pos i).not_gt h

lemma Edge.entry (h : D.Edge i j) (fr : RootFrame R ρ) :
    ∃ m : ℕ, 0 < m ∧ 2 * (D.node i ⬝ᵥ D.node j) = -(m:ℝ) * D.sq i := by
  obtain ⟨n,hn,_⟩ := reflect_root fr (D.α i) (D.α j)
  change 2 * (D.node i ⬝ᵥ D.node j) = n * D.sq i at hn
  have hn' : (n:ℝ) < 0 := neg_of_mul_neg_left (hn ▸ mul_neg_of_pos_of_neg two_pos h) (D.sq_pos i).le
  have hp : 0 < -n := by exact_mod_cast neg_pos.mpr hn'
  have he : ((-n).toNat:ℝ) = -(n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp.le
  exact ⟨(-n).toNat,by omega,by rw [he,neg_neg,hn]⟩

lemma chamber_sq (h : 0 < w ⬝ᵥ u) : 0 < u ⬝ᵥ u := by
  have hu : u ≠ 0 := by rintro rfl; rw [dotProduct_zero] at h; exact h.false
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hu))

lemma chamber_pair (fr : RootFrame R ρ) (i j : K) {t : ℝ} (ht : 0 ≤ t) :
    0 < D.sq i + 2 * t * (D.node i ⬝ᵥ D.node j) + t^2 * D.sq j := by
  obtain ⟨w,hw⟩ := fr.chamber
  have hp : 0 < w ⬝ᵥ (D.node i + t • D.node j) := by
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (hw _) (mul_nonneg ht (hw _).le)
  have hh := chamber_sq hp
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (D.node j) (D.node i)] at hh
  unfold sq
  linarith

lemma edge_shorter (fr : RootFrame R ρ)
    (h : 2 * (D.node i ⬝ᵥ D.node j) = -D.sq i)
    (hn : ∃ n : ℕ, 0 < n ∧ 2 * (D.node j ⬝ᵥ D.node i) = -(n:ℝ) * D.sq j) :
    D.Thin i j ∨ D.Multiple i j := by
  obtain ⟨n,hn,hj⟩ := hn
  rw [dotProduct_comm] at hj
  have he : D.sq i = (n:ℝ) * D.sq j := by linarith
  have hu : D.sq i < 4 * D.sq j := by
    linarith [chamber_pair (D:=D) fr i j (t:=2) (by norm_num)]
  have hn' : (n:ℝ) < 4 := lt_of_mul_lt_mul_right (he ▸ hu) (D.sq_pos j).le
  have hb : n < 4 := by exact_mod_cast hn'
  interval_cases n
  · exact Or.inl ⟨by simpa using he,h⟩
  · exact Or.inr ⟨Or.inl (by simpa using he),h⟩
  exact Or.inr ⟨Or.inr (by simpa using he),h⟩

lemma Thin.symm (h : D.Thin i j) : D.Thin j i :=
  ⟨h.1.symm,by rw [dotProduct_comm,h.2,h.1]⟩

lemma Multiple.edge (h : D.Multiple i j) : D.Edge i j := by
  unfold Edge
  linarith [h.2,D.sq_pos i]

lemma Multiple.lt (h : D.Multiple i j) : D.sq j < D.sq i := by
  rcases h.1 with h|h <;> linarith [D.sq_pos j]

theorem Edge.cases (h : D.Edge i j) (fr : RootFrame R ρ) :
    D.Thin i j ∨ D.Multiple i j ∨ D.Multiple j i := by
  have hi := h.entry fr
  have hj := h.symm.entry fr
  obtain ⟨m,hm,he⟩ := hi
  obtain ⟨n,hn,hf⟩ := hj
  by_cases hm' : m = 1
  · rw [hm',Nat.cast_one,neg_one_mul] at he
    exact (edge_shorter fr he ⟨n,hn,hf⟩).imp_right Or.inl
  by_cases hn' : n = 1
  · rw [hn',Nat.cast_one,neg_one_mul] at hf
    rcases edge_shorter fr hf ⟨m,hm,he⟩ with h|h
    · exact Or.inl h.symm
    exact Or.inr (Or.inr h)
  have hi : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hj : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  rw [dotProduct_comm] at hf
  exfalso
  linarith [mul_le_mul_of_nonneg_right hi (D.sq_pos i).le,
    mul_le_mul_of_nonneg_right hj (D.sq_pos j).le,
    chamber_pair (D:=D) fr i j (t:=1) (by norm_num)]

theorem multiple_of_short (D : SimpleRoots R K) (fr : RootFrame R ρ)
    (hi : D.sq i < 2) : ∃ p q, D.sq p = 2 ∧ D.Multiple p q := by
  classical
  let S := Finset.univ.filter (fun j => D.sq j = 2)
  obtain ⟨l,hl⟩ := D.long_simple fr
  have hs : S.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  have hn : S ≠ Finset.univ := by
    intro h
    have h' : i ∈ S := h.symm ▸ mem_univ i
    exact hi.ne (mem_filter.mp h').2
  obtain ⟨p,hp,q,hq,hpq⟩ := D.connected S hs hn
  have hp' : D.sq p = 2 := (mem_filter.mp hp).2
  have hq' : D.sq q < 2 := lt_of_le_of_ne (fr.short _) fun e => hq (mem_filter.mpr ⟨mem_univ q,e⟩)
  refine ⟨p,q,hp',?_⟩
  have he : D.Edge p q := hpq
  rcases he.cases fr with h|h|h
  · linarith [h.1]
  · exact h
  linarith [h.lt]

end Kpz.Yangian.SimpleRoots

