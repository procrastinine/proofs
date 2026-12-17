import Kpz.ThermalCurrent.VertexQuadraticCommute
import Kpz.ThermalCurrent.VertexRootUnique

/-!
# A tower of coisometries for the exceptional sites

Each auxiliary power has an orthogonal decomposition after tensoring
with the site. Its possible split eigenvalues are indexed by three
distinct positions, and each position occurs at most once. At zero
only the top position remains.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Casimir
open Reduction PairSpectrum

namespace ShortRoot

variable {Z Z' Z'' : Stage G} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}

open scoped ComplexOrder

structure Modes (A : Rep G α) (V : Rep G (Fin d)) (s : ℕ) (h : ℝ) where
  F : Type
  finite : Fintype F
  P : PairSpectrum A V F
  irred : P.Irreducible
  f : F ↪ Fin 3
  eig : ∀ i, P.x i + h/2 = Chain.mode s h (f i)
  zero : s = 0 → ∀ i, f i = 0

attribute [instance] Modes.finite

/-- The starting auxiliary spin is the trivial representation. -/
def Modes.first [NeZero d] (V : Rep G (Fin d)) (h : ℝ) :
    Modes (Stage.first G).A V 0 h := by
  let P : PairSpectrum (Stage.trivial G) V Unit :=
    { P := fun _ => 1
      x := fun _ => 0
      complete := by simp
      nonzero := fun _ => one_ne_zero
      herm := fun _ => Matrix.conjTranspose_one
      idem := fun _ => Matrix.one_mul _
      orth := fun i j hij => (hij (Subsingleton.elim _ _)).elim
      inv := fun _ _ => Commute.one_left _
      eig := fun _ => by simp [pairX,Stage.trivial] }
  have hP : P.Irreducible := by
    intro j M _ _ he
    let Z := M.submatrix (fun i => (0,i)) (fun i => (0,i))
    have hm (a : Fin N) : Z * V.T a = V.T a * Z := by
      ext i k
      have eq := congrArg (fun A => A (0,i) (0,k)) (he a).eq
      simpa [siteL,siteR,Stage.trivial,Matrix.mul_apply,Fintype.sum_prod_type,
        Z] using eq
    obtain ⟨z,hz⟩ := V.irred Z hm
    refine ⟨z,?_⟩
    ext ⟨a,i⟩ ⟨b,k⟩
    fin_cases a
    fin_cases b
    simpa [P,Z,Matrix.one_apply] using congrArg (fun A => A i k) hz
  exact ⟨Unit,inferInstance,P,hP,⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ => by change 0 + h/2 = (0:ℕ) + h/2; simp,fun _ _ => rfl⟩

def levelCas (s : ℕ) (h : ℝ) := 2*(s:ℝ)*(s+h-1)

structure Tower (V : Rep G (Fin d)) (h : ℝ) where
  pos : 3 ≤ h
  level : ℕ → Stage G
  size : ∀ j, (N:ℝ)*(level j).A.cT = levelCas j h
  modes : ∀ j, Modes (level j).A V j h
  step : ∀ j, Transition (level j).A (level (j+1)).A
  commute : ∀ j a b, (step (j+1)).E a * (step j).E b =
    (step (j+1)).E b * (step j).E a

open Branching

namespace Chain

variable {L J : Type} [Fintype L] [Fintype J] {U : RootBasis V L J} {ρ θ ν τ : L → ℝ}

/-- Additional information used to compare dimensions and to
identify copies of the adjoint action in a thermal estimate. -/
structure Generated (C : Chain U ρ θ ν τ h) (T : Tower V h) : Prop where
  first : T.level 0 = Stage.first G
  tops : ∀ j, Stage.HasTop U (by
    let _ : Nonempty J := ⟨C.highest.choose⟩
    exact C.frame.positive.ne') θ j (T.level j)
  primitive : ∃ (B : Rep G (Fin N)) (t : Matrix (Fin N) Unit ℂ),
    IsAdjoint B ∧ (onRep U (by
      let _ : Nonempty J := ⟨C.highest.choose⟩
      exact C.frame.positive.ne') B).HighestColumn θ t ∧
    ∀ j a, ((T.step j).E a)ᴴ * (T.level (j+1)).v = t a () • (T.level j).v

theorem create [NeZero d] [NeZero N] [Nonempty J] (C : Chain U ρ θ ν τ h)
    {x : Matrix (Fin d) Unit ℂ} (hx : U.HighestColumn ν x)
    (hb : IsAdjoint B) (ht : (onRep U C.frame.positive.ne' B).HighestColumn θ t) :
    ∃ T : Tower V h, Generated C T := by
  have hh : θ ≠ 0 := fun hz => by simpa [hz] using C.norm
  obtain ⟨Z,hz,hg,he⟩ := Stage.tower C.frame ht hh
  let M (j : ℕ) := Classical.choice (he j)
  have hm (j : ℕ) : Nonempty (Modes (Z j).A V j h) := by
    cases j with
    | zero => rw [hz]; exact ⟨Modes.first V h⟩
    | succ j =>
      obtain ⟨F,fi,P,hP,f,hf⟩ := C.modes hx (Nat.succ_pos j)
        (onRep_matches U C.frame.positive.ne' _) (hg (j+1))
      exact ⟨⟨F,fi,P,hP,f,hf,fun h => ((Nat.succ_ne_zero _) h).elim⟩⟩
  refine ⟨⟨C.pos,Z,?_,fun j => Classical.choice (hm j),fun j => (M j).transition hb,
    fun j a b => (M j).raise_commute (M (j+1)) hb a b⟩,
    hz,hg,B,t,hb,ht,fun j a => ?_⟩
  · intro j
    cases j with
    | zero => rw [hz]; simp [Stage.first,Stage.trivial,levelCas]
    | succ j =>
      have hr := (onRep_matches U C.frame.positive.ne' (Z (j+1)).A).frame C.frame
        (nontrivial (hg (j+1)) (smul_ne_zero (by positivity) hh))
      rw [hr.casimir (hg (j+1)),C.auxCas,levelCas]
  change ((M j).down a)ᴴᴴ * (Z (j+1)).v = _
  rw [conjTranspose_conjTranspose,(M j).down_top]

variable {S : Kpz.LaxFamily.Setting N d} {U : RootBasis S.V L J}

theorem tower (C : Chain U ρ θ ν τ h)
    {x : Matrix (Fin d) Unit ℂ} (hx : U.HighestColumn ν x) :
    ∃ T : Tower S.V h, Generated C T := by
  have : NeZero N := ⟨S.N_pos.ne'⟩
  have : NeZero d := ⟨by have := S.two_le; omega⟩
  obtain ⟨i,hi⟩ := C.highest
  have : Nonempty J := ⟨i⟩
  refine C.create hx (adjointRep_isAdjoint S) (t:=Branching.column S.V (U.E i))
    ⟨root_nonzero C.frame i,fun j => ?_,fun a => ?_⟩
  · apply killed (U.root j)
    rw [U.raise]
    apply sum_eq_zero
    intro k _
    have hh : U.N j i k = 0 := by
      by_contra hn
      have he := C.longest k
      rw [RootBasis.weight_add hn,hi,add_dotProduct,dotProduct_add,dotProduct_add,
        C.norm,dotProduct_comm (U.rootWeight j) θ] at he
      linarith [C.dominant j,square_positive U j]
    rw [hh,Complex.ofReal_zero,zero_smul]
  rw [← congrFun hi a]
  exact diagonal_column _ _ _

end Chain
end ShortRoot
end Kpz.ThermalCurrent
