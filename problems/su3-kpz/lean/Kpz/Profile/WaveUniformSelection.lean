module

public import Kpz.Profile.WaveUniformPartition
public import Kpz.Profile.WaveUniformTrack

/-!
# Quotient columns in the two flag orders

A column of the diagonal block is the orthogonal residual after
removing the columns of earlier intervals. For the dual transport
the same statement applies after reversing the intervals.
-/

@[expose] public section

noncomputable section

open Matrix

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n m k : ℕ} {A B G U V : SquareMatrix n}

namespace Groups

def reverse (P : Groups n m) : Groups n m where
  label := Fin.rev ∘ P.label
  peak := P.peak ∘ Fin.rev
  section_eq b := by simp [P.section_eq]

lemma reverse_blocks (P : Groups n m) (A : SquareMatrix n) : P.reverse.blocks A = P.blocks A := by
  ext i j
  simp only [blocks,Matrix.of_apply,reverse,Function.comp_apply,Fin.rev_inj]

lemma reverse_upper (P : Groups n m) (ha : A.BlockTriangular P.label) :
    A⁻¹ᴴ.BlockTriangular P.reverse.label := by
  intro i j hij
  have he : P.label i < P.label j := Fin.rev_lt_rev.mp hij
  rw [conjTranspose_apply,upper_inverse ha he,star_zero]

lemma blocks_upper (P : Groups n m) (A : SquareMatrix n) :
    (P.blocks A).BlockTriangular P.label := by
  intro i j hij
  simp only [blocks,Matrix.of_apply,ite_eq_right hij.ne']

/-- Previous columns followed by a single current column. -/
structure Selection (P : Groups n m) (j : Fin n) (k : ℕ) where
  idx : Fin (k+1) → Fin n
  inj : Function.Injective idx
  last : idx (Fin.last k) = j
  earlier : ∀ i : Fin k, P.label (idx i.castSucc) < P.label j
  cover : ∀ i, P.label i < P.label j → i ∈ Set.range idx

variable {P : Groups n m} {j : Fin n}

def Selection.of_prior (f : Fin k → Fin n) (hf : Function.Injective f)
    (hs : ∀ i, P.label (f i) < P.label j)
    (hc : ∀ i, P.label i < P.label j → i ∈ Set.range f) : Selection P j k where
  idx := Fin.lastCases j f
  inj := by
    intro i l
    induction i using Fin.lastCases <;> induction l using Fin.lastCases
    · exact fun _ => rfl
    · rename_i l
      simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using
        (show j = f l → Fin.last k = l.castSucc from fun h =>
          (hs l).ne (congrArg _ h.symm) |>.elim)
    · rename_i i
      simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using
        (show f i = j → i.castSucc = Fin.last k from fun h =>
          (hs i).ne (congrArg _ h) |>.elim)
    · simp only [Fin.lastCases_castSucc,Fin.castSucc_inj]
      exact fun h => hf h
  last := Fin.lastCases_last
  earlier := fun i => by simpa only [Fin.lastCases_castSucc] using hs i
  cover := by
    intro i hi
    obtain ⟨l,rfl⟩ := hc i hi
    exact ⟨l.castSucc,Fin.lastCases_castSucc _⟩

namespace Selection

variable (J : Selection P j k)

def frame (U : SquareMatrix n) := U.submatrix id J.idx

lemma frame_unit (hu : Uᴴ * U = 1) : (J.frame U)ᴴ * J.frame U = 1 := by
  rw [frame,conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    hu,Matrix.submatrix_one J.idx J.inj]

lemma support (ha : A.BlockTriangular P.label) (h : P.blocks A = 1)
    (i : Fin n) (hi : i ∉ Set.range J.idx) : A i j = 0 := by
  rcases lt_trichotomy (P.label i) (P.label j) with h'|h'|h'
  · exact (hi (J.cover i h')).elim
  · have hp : i ≠ j := fun he => hi ⟨Fin.last k,J.last.trans he.symm⟩
    simpa only [blocks,of_apply,ite_eq_left h',one_apply_ne hp] using
      congrArg (fun M : SquareMatrix n => M i j) h
  exact ha h'

lemma coordinates (ha : A.BlockTriangular P.label) (hd : A.det ≠ 0) :
    ∃ c : Fin (k+1) → ℂ, c (Fin.last k) = 1 ∧
      (J.frame A) *ᵥ c = (P.blocks A).col j := by
  let T := A⁻¹ * P.blocks A
  have ht : T.BlockTriangular P.label := (upper_inverse ha).mul (P.blocks_upper _)
  have hh : P.blocks T = 1 := by
    have he : P.blocks (P.blocks A) = P.blocks A := by
      ext i j
      by_cases h : P.label i = P.label j <;> simp [blocks,h]
    unfold T
    rw [P.blocks_mul (upper_inverse ha) (P.blocks_upper _),he,
      ← P.blocks_mul (upper_inverse ha) ha,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      P.blocks_one]
  refine ⟨fun i => T (J.idx i) j,?_,?_⟩
  · change T (J.idx (Fin.last k)) j = 1
    rw [J.last]
    simpa [blocks] using
      congrArg (fun M : SquareMatrix n => M j j) hh
  funext i
  have he : A * T = P.blocks A := Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)
  change (∑ l, A i (J.idx l) * T (J.idx l) j) = P.blocks A i j
  refine (Fintype.sum_of_injective J.idx J.inj _ (fun l => A i l * T l j)
    (fun l hl => by rw [J.support ht hh l hl,mul_zero]) (fun l => rfl)).trans ?_
  exact congrArg (fun M : SquareMatrix n => M i j) he

end Selection

end Groups

namespace Partition

variable (P : Partition n m)

def forward (j : Fin n) : P.toGroups.Selection j (P.lo (P.label j)) := by
  have hl := (P.inside j).1
  let f : Fin (P.lo (P.label j)) → Fin n := fun i => ⟨i.val,i.isLt.trans_le (hl.trans j.isLt.le)⟩
  refine Groups.Selection.of_prior f (fun _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h)) ?_ ?_
  · intro i
    exact lt_of_not_ge fun h => i.isLt.not_ge ((P.left _ _).mp h)
  intro i hi
  exact ⟨⟨i.val,lt_of_not_ge fun h => hi.not_ge ((P.left _ _).mpr h)⟩,Fin.ext rfl⟩

def backward (j : Fin n) : P.toGroups.reverse.Selection j (n - P.hi (P.label j)) := by
  have hr := P.range (P.label j)
  let f : Fin (n - P.hi (P.label j)) → Fin n := fun i => ⟨P.hi (P.label j)+i.val,by omega⟩
  refine Groups.Selection.of_prior f (fun _ _ h => Fin.ext
    (Nat.add_left_cancel (congrArg Fin.val h))) ?_ ?_
  · intro i
    exact Fin.rev_lt_rev.mpr (lt_of_not_ge fun h =>
      (Nat.le_add_right _ i.val).not_gt ((P.right _ _).mp h))
  intro i hi
  have hl := le_of_not_gt fun h => (Fin.rev_lt_rev.mp hi).not_ge ((P.right _ _).mpr h)
  exact ⟨⟨i.val - P.hi (P.label j),by omega⟩,Fin.ext (Nat.add_sub_of_le hl)⟩

end Partition

end Kpz.Profile.UniformColour.Certificate.Angular
