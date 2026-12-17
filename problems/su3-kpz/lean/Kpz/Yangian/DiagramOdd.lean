import Kpz.Yangian.DiagramSign
import Kpz.Yangian.DiagramScale
import Kpz.ThermalCurrent.ClassicalTransport

/-!
# The odd orthogonal spinor on a classical path

The signed-axis description of roots determines the full type B
frame, so one choice of coordinates supplies the physical rational
square as well as the tower of auxiliary spins.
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

namespace ClassicalPath

variable (P : D.ClassicalPath p x n 1)

include P

lemma odd_highest [DecidableEq K] (H : D.HighestWeight (Pi.single p 1) v)
    (a : ℕ) (ha : a ≤ n) : axis D p x 1 a ⬝ᵥ H.ν = 1/2 := by
  induction a with
  | zero =>
    rw [axis,one_smul,H.simple_eval,Pi.single_eq_same,Nat.cast_one,one_mul]
    linarith [P.origin]
  | succ a ih =>
    have hn : x a ≠ p := by
      intro h
      have he := P.norm a ha
      rw [h] at he
      linarith [P.origin]
    rw [axis,add_dotProduct,ih (by omega),H.simple_eval,Pi.single_eq_of_ne hn,
      Nat.cast_zero,zero_mul,add_zero]


lemma odd_frame (A : Axes (directions D p x n 1)) (fr : RootFrame R ρ) :
    OddFrame (A.basis R) := by
  have ht (a) (ha : a ≤ n) :
      Axes.chart (directions D p x n 1) (axis D p x 1 a) = Pi.single (direction n a) 1 := by
    simpa only [one_pow] using chart_axis A (by norm_num) a ha
  have hf (a : Fin (n+1)) : direction n (n-a.val) = a :=
    Fin.ext (show n-(n-a.val)=a.val by omega)
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [A.root]
    rcases P.positive_decomposition (Or.inl rfl) fr j with ⟨_,a,ha,he⟩ | ⟨a,b,ha,hb,he|he⟩
    · exact Or.inl ⟨direction n a,by rw [he,ht _ ha]⟩
    · right
      have hne : a ≠ b := by
        intro h
        subst b
        have h := fr.short j
        rw [he,add_dotProduct,dotProduct_add,P.orthogonal _ _ ha ha,ite_eq_left rfl] at h
        norm_num at h
      rcases lt_or_gt_of_ne hne with hab|hab
      · refine ⟨direction n b,direction n a,Fin.mk_lt_mk.mpr (by omega),Or.inl ?_⟩
        rw [he,map_add,ht _ ha,ht _ hb]
        exact add_comm _ _
      · refine ⟨direction n a,direction n b,Fin.mk_lt_mk.mpr (by omega),Or.inl ?_⟩
        rw [he,map_add,ht _ ha,ht _ hb]
    · right
      have hba : b < a := by
        obtain ⟨w,hw⟩ := fr.chamber
        have hpos : ∀ k, 0 < w ⬝ᵥ R.rootWeight k := hw
        have h := hpos j
        rw [he,dotProduct_sub] at h
        rcases lt_trichotomy a b with hab|hab|hab
        · obtain ⟨k,hk⟩ := P.difference fr hab hb
          have h' := hpos k
          rw [hk,dotProduct_sub] at h'
          linarith
        · subst b
          linarith
        exact hab
      refine ⟨direction n a,direction n b,Fin.mk_lt_mk.mpr (by omega),Or.inr ?_⟩
      rw [he,map_sub,ht _ ha,ht _ hb]
  · intro a
    obtain ⟨j,hj⟩ := P.axis_root fr (n-a.val) (Nat.sub_le _ _)
    exact ⟨j,by rw [A.root,hj,inv_one,one_smul,ht _ (Nat.sub_le _ _),hf]⟩
  intro a b hab
  obtain ⟨j,hj⟩ := P.difference fr (a:=n-b.val) (b:=n-a.val)
    (by omega) (Nat.sub_le _ _)
  exact ⟨j,by rw [A.root,hj,map_sub,ht _ (Nat.sub_le _ _),ht _ (Nat.sub_le _ _),hf,hf]⟩

theorem odd_rows [NeZero d] [DecidableEq K] (fr : RootFrame R ρ)
    (full : Kpz.ThermalRegister.Casimir.FullRank R.rootWeight)
    (H : D.HighestWeight (Pi.single p 1) v) {Y : Matrix (Fin d) Unit ℂ}
    (hx : R.HighestColumn H.ν Y) : GradedSite V ∧ Nonempty (RationalSquare V) := by
  have P' : D.ClassicalPath p x n ((1:ℝ)^2) := by simpa using P
  have A := P'.axes one_pos full
  have h := A.highest hx
  have he : Axes.chart (directions D p x n 1) H.ν = fun _ => 1/2 := by
    funext i
    rw [Axes.chart_apply,directions,one_pow,inv_one,one_smul,P.odd_highest H _ (Nat.sub_le _ _)]
  rw [he] at h
  have G := P.odd_frame A fr
  exact ⟨G.rows (A.frame fr) (Nat.succ_le_succ P.npos) h,G.rational (A.frame fr) h⟩

end ClassicalPath

end Kpz.Yangian.SimpleRoots
