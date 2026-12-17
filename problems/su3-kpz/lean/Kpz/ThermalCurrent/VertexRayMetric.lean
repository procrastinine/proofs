import Kpz.ThermalCurrent.VertexRayPath

/-!
# From table tests to Lie brackets

Signed entries in the table represent Cartan weights of the physical
site. A zero in the squared-difference test yields an exact vector
identity, which becomes a nonzero bracket when the two addends have
negative pairing.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


variable {r m' : ℕ}

namespace Data

variable {D : Data r m'} {e : Fin r ≃ J} (P : D.Path) (h : D.Realized U e)
    (H : RootFrame U ρ)

def vector (U : RootBasis V L J) (e : Fin r ≃ J) (a : Label r) : L → ℝ :=
  (a.1:ℝ) • U.rootWeight (e a.2)

def root (D : Data r m') (U : RootBasis V L J) (e : Fin r ≃ J) :=
  U.rootWeight (e D.highest)

def jointWeight (D : Data r m') (U : RootBasis V L J) (e : Fin r ≃ J) (a : Label r) :=
  D.root U e + vector U e a

@[simp] lemma vector_root (i : Fin r) : vector U e (1,i) = U.rootWeight (e i) := by
  simp [vector]

@[simp] lemma vector_site : vector U e D.site = D.root U e := by
  simp [site,root]

include h

lemma Realized.inner (a b : Label r) :
    (D.scale:ℝ) * (vector U e a ⬝ᵥ vector U e b) = D.inner a b := by
  rw [vector,vector,Data.inner,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    Int.cast_mul,Int.cast_mul,← h]
  ring

lemma Realized.length (a b : Label r) :
    (D.scale:ℝ) * ((vector U e a - vector U e b) ⬝ᵥ (vector U e a - vector U e b)) =
      D.lengthSq a b := by
  rw [lengthSq,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm
    (vector U e b) (vector U e a)]
  push_cast
  rw [← h.inner,← h.inner,← h.inner]
  ring

lemma Realized.pair (a : Label r) (j : Fin r) :
    (D.scale:ℝ) * (U.rootWeight (e j) ⬝ᵥ D.jointWeight U e a) =
      (D.inner (1,j) D.site + D.inner (1,j) a : ℤ) := by
  rw [jointWeight,dotProduct_add,mul_add,Int.cast_add,← h.inner,← h.inner,
    vector_root,vector_site]

include P

omit h in
lemma positive : 0 < (D.scale:ℝ) := by exact_mod_cast P.pos

lemma Realized.addition {a b c : Label r} (hz : D.differenceSq a b c = 0) :
    vector U e a = vector U e b + vector U e c := by
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  apply (mul_eq_zero.mp (show (D.scale:ℝ) * _ = 0 from ?_)).resolve_left (positive P).ne'
  have he := congrArg (fun t : ℤ => (t:ℝ)) hz
  unfold differenceSq at he
  push_cast at he
  rw [← h.inner,← h.inner,← h.inner,← h.inner,← h.inner,← h.inner] at he
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_add,
    add_dotProduct,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm (vector U e b) (vector U e a),
    dotProduct_comm (vector U e c) (vector U e a),
    dotProduct_comm (vector U e c) (vector U e b)]
  linarith

lemma Realized.splits {i j k : Fin r} (hs : D.split k i j) :
    U.rootWeight (e k) = U.rootWeight (e i) + U.rootWeight (e j) := by
  simpa only [vector_root] using h.addition P hs

lemma Realized.shortest : Shortest U (D.root U e) := by
  refine ⟨⟨e D.highest,rfl⟩,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := e.surjective j
  apply le_of_mul_le_mul_left _ (positive P)
  rw [root,h,h]
  exact_mod_cast P.least i

lemma Realized.generates : Generates U (D.root U e) (e D.omitted) := by
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rcases P.generates i with hz|rfl|hl|⟨a,b,hs⟩
  · exact Or.inl ((mul_eq_zero.mp (by rw [root,h,hz,Int.cast_zero] :
      (D.scale:ℝ) * (D.root U e ⬝ᵥ U.rootWeight (e i)) = 0)).resolve_left (positive P).ne')
  · exact Or.inr (Or.inl rfl)
  · refine .inr (.inr (.inl (lt_of_mul_lt_mul_left ?_ (positive P).le)))
    rw [root,h,h]
    exact_mod_cast hl
  exact .inr (.inr (.inr ⟨e a,e b,h.splits P hs⟩))

include H in
lemma Realized.bracket {i j k : Fin r} (hs : D.split k i j) :
    U.N (e i) (e j) (e k) ≠ 0 := by
  exact sum_nonzero H (h.splits P hs)

end Data
end ShortRoot
end Kpz.ThermalCurrent
