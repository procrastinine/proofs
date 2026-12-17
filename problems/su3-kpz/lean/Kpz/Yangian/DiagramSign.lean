import Kpz.Yangian.DiagramClassicalRoots

/-!
# Positive roots along both classical paths

Each simple reflection either changes the sign of one axis or
interchanges two neighbors. The central root is a single axis
in type B and twice one axis in type C. Descent therefore gives
a uniform description by one or two signed axes.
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

variable {x y : ℕ → K} {m n a₀ b₀ : ℕ}

def mirror (t : I → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun z := z - ((2 * (z ⬝ᵥ t)) / (t ⬝ᵥ t)) • t
  map_add' z w := by rw [add_dotProduct,mul_add,add_div,add_smul]; abel
  map_smul' s z := by
    rw [smul_dotProduct,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul]
    congr 2
    ring

lemma mirror_apply (t z : I → ℝ) :
    mirror t z = z - ((2 * (z ⬝ᵥ t)) / (t ⬝ᵥ t)) • t := rfl

lemma mirror_back {s : I → ℝ} {t : ℝ} (hp : 0 < s ⬝ᵥ s)
    (he : 2 * (s ⬝ᵥ u) = t * (s ⬝ᵥ s)) :
    mirror s (u - t • s) = u := by
  have ht : 2 * ((u - t • s) ⬝ᵥ s) / (s ⬝ᵥ s) = -t := by
    rw [div_eq_iff hp.ne',sub_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm u s]
    linarith
  rw [mirror_apply,ht,neg_smul,sub_neg_eq_add,sub_add_cancel]

namespace ClassicalPath

def Signed (D : SimpleRoots R K) (p : K) (x : ℕ → K) (n : ℕ) (r : ℝ) (v : I → ℝ) : Prop :=
  ∃ i, i ≤ n ∧ (v = axis D p x r i ∨ v = -axis D p x r i)

variable {r : ℝ} (P : D.ClassicalPath p x n r)
include P

lemma mirror_axis (k : K) (i : ℕ) (hi : i ≤ n) :
    Signed D p x n r (mirror (D.node k) (axis D p x r i)) := by
  rw [mirror_apply]
  rcases P.cover k with rfl|⟨j,hj,rfl⟩
  · rw [P.axis_center _ hi]
    by_cases he : i = 0
    · subst i
      refine ⟨0,hi,Or.inr ?_⟩
      have h : 2 * 1 / (D.node k ⬝ᵥ D.node k) = 2*r := by
        rw [div_eq_iff (show D.node k ⬝ᵥ D.node k ≠ 0 from (R.root_length _).ne'),
          mul_assoc, show r * (D.node k ⬝ᵥ D.node k) = 1 from P.origin]
      rw [axis,ite_eq_left rfl,h]
      module
    exact ⟨i,hi,Or.inl (by rw [ite_eq_right he,mul_zero,zero_div,zero_smul,sub_zero])⟩
  rw [P.axis_arm _ _ hi hj,show D.node (x j) ⬝ᵥ D.node (x j) = 2*r from P.norm j hj]
  have h₂ : (2:ℝ)*r ≠ 0 := mul_ne_zero two_ne_zero P.pos.ne'
  by_cases he : j = i
  · subst i
    refine ⟨j+1,hj,Or.inl ?_⟩
    rw [ite_eq_left rfl, mul_neg, neg_div, div_self h₂,neg_smul,one_smul,sub_neg_eq_add]
    rfl
  rw [ite_eq_right he]
  by_cases hf : j+1 = i
  · subst i
    refine ⟨j,by omega,Or.inl ?_⟩
    rw [ite_eq_left rfl,div_self h₂,one_smul,
      show axis D p x r (j+1) = axis D p x r j + D.node (x j) from rfl,add_sub_cancel_right]
  exact ⟨i,hi,Or.inl (by rw [ite_eq_right hf,mul_zero,zero_div,zero_smul,sub_zero])⟩

lemma mirror_signed (k : K) (h : Signed D p x n r u) :
    Signed D p x n r (mirror (D.node k) u) := by
  obtain ⟨i,hi,h⟩ := h
  have he := P.mirror_axis k i hi
  rcases h with rfl|rfl
  · exact he
  obtain ⟨j,hj,hj'⟩ := he
  rw [map_neg]
  exact ⟨j,hj,hj'.symm.imp (fun h => by rw [h,neg_neg]) (congrArg Neg.neg)⟩


lemma signed_decomposition (hr : r = 1 ∨ r = 1/2) (fr : RootFrame R ρ) (a : J) :
    (r = 1 ∧ Signed D p x n r (R.rootWeight a)) ∨
    ∃ u v, Signed D p x n r u ∧ Signed D p x n r v ∧ R.rootWeight a = u + v := by
  by_cases h : ∃ i, a = D.α i
  · obtain ⟨k,rfl⟩ := h
    rcases P.cover k with rfl|⟨j,hj,rfl⟩
    · rcases hr with rfl|rfl
      · exact Or.inl ⟨rfl,0,Nat.zero_le _,Or.inl (by rw [axis,one_smul]; rfl)⟩
      refine Or.inr ⟨_,_,⟨0,Nat.zero_le _,Or.inl rfl⟩,⟨0,Nat.zero_le _,Or.inl rfl⟩,?_⟩
      change D.node k = _
      rw [axis]
      module
    exact Or.inr ⟨_,_,⟨j+1,hj,Or.inl rfl⟩,⟨j,by omega,Or.inr rfl⟩,
      (P.node_difference _).trans (sub_eq_add_neg _ _)⟩
  obtain ⟨i,l,b,_,hl,hn,hb⟩ := D.descend fr a (not_exists.mp h)
  have he : mirror (D.node i) (R.rootWeight b) = R.rootWeight a := by
    rw [hb]
    exact mirror_back (R.root_length _) hn
  rcases signed_decomposition hr fr b with ⟨hr,ha⟩ | ⟨u,v,hu,hv,huv⟩
  · exact Or.inl ⟨hr,he ▸ P.mirror_signed i ha⟩
  exact Or.inr ⟨_,_,P.mirror_signed i hu,P.mirror_signed i hv,by rw [← map_add,← huv,he]⟩
termination_by D.height a

theorem positive_decomposition (hr : r = 1 ∨ r = 1/2) (fr : RootFrame R ρ) (a : J) :
    (r = 1 ∧ ∃ i, i ≤ n ∧ R.rootWeight a = axis D p x r i) ∨
    ∃ i j, i ≤ n ∧ j ≤ n ∧
      (R.rootWeight a = axis D p x r i + axis D p x r j ∨
       R.rootWeight a = axis D p x r i - axis D p x r j) := by
  obtain ⟨w,hw⟩ := fr.chamber
  have hpos : ∀ k, 0 < w ⬝ᵥ R.rootWeight k := hw
  have h₃ := hpos a
  rcases P.signed_decomposition hr fr a with ⟨he,i,hi,h|h⟩ | ⟨u,v,⟨i,hi,h₁⟩,⟨j,hj,h₂⟩,he⟩
  · exact Or.inl ⟨he,i,hi,h⟩
  · rw [h,dotProduct_neg] at h₃
    linarith [P.positive_axis hpos i]
  right
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
  · exact ⟨i,j,hi,hj,Or.inl he⟩
  · exact ⟨i,j,hi,hj,Or.inr (he.trans (sub_eq_add_neg _ _).symm)⟩
  · exact ⟨j,i,hj,hi,Or.inr (by rw [he,add_comm,sub_eq_add_neg])⟩
  rw [he,dotProduct_add,dotProduct_neg,dotProduct_neg] at h₃
  linarith [P.positive_axis hpos i,P.positive_axis hpos j]

end ClassicalPath

end Kpz.Yangian.SimpleRoots
