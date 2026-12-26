import Kpz.YangianCorrected.HighestLine
import Kpz.YangianCorrected.CoefficientMap

/-!
# Modules with a spin and a level-one vector

A finite-dimensional module is given by a spin and a vector operator that
satisfy the Serre relation. One can form its product with a doublet at any
rapidity, on either side. A homomorphism into such a product corresponds to a
homomorphism from a product with the doublet, whose rapidity is displaced by
two.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix Module
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The relations between a spin and its level-one vector. -/
structure Level {A : Type*} [Ring A] (S J : Triple A) : Prop where
  spin : Spin S
  vector : Covariant S J
  serre : residual S J = 0

namespace Level
variable {A B : Type*} [Ring A] [Ring B] {S J : Triple A}

theorem zero : Level (0 : Triple A) 0 :=
  ⟨covariant_zero _,covariant_zero _,by simp [residual]⟩

theorem map {R : Type*} [CommRing R] [Algebra R A] [Algebra R B] (h : Level S J) (φ : A →ₐ[R] B) :
    Level (φ ∘ S) (φ ∘ J) := by
  have hc {q j k : Triple A} (h : Coefficients q j k) : Coefficients (φ ∘ q) (φ ∘ j) (φ ∘ k) := by
    have hb (x y : A) : ⁅φ x,φ y⁆ = φ ⁅x,y⁆ := by simp only [Ring.lie_def,map_sub,map_mul]
    constructor <;> simp only [Function.comp_apply,hb,h.ee,h.ef,h.eh,h.fe,h.ff,h.fh,h.he,h.hf,h.hh,
      map_zero,map_neg,map_mul,map_ofNat]
  refine ⟨hc h.spin,hc h.vector,?_⟩
  have := congrArg φ h.serre
  simpa only [residual,Ring.lie_def,map_sub,map_mul,map_ofNat,map_zero,Function.comp_apply] using this

variable [Algebra ℂ A]

private theorem doublet (u : ℂ) : Covariant (T (A:=A)) (u • T) ∧ residual (T (A:=A)) (u • T) = 0 := by
  have hs := Fundamental.spin (A:=A)
  constructor
  · constructor <;> simp only [Pi.smul_apply,Ring.lie_def,mul_smul_comm,smul_mul_assoc,← smul_sub] <;>
      simp only [← Ring.lie_def,hs.ee,hs.ef,hs.eh,hs.fe,hs.ff,hs.fh,hs.he,hs.hf,hs.hh,smul_zero,smul_neg]
  · simp only [residual,Pi.smul_apply,Ring.lie_def,mul_smul_comm,smul_mul_assoc,← smul_sub]
    simp only [← Ring.lie_def,hs.ef,sub_self,smul_zero,zero_mul,mul_zero,lie_self]

/-- The level-one vector of a product with a doublet at rapidity u, placed on the side s. -/
def joined (S J : Triple A) (s : Bool) (u : ℂ) : Triple (Block A) :=
  u • T + if s then plus S J else minus S J

theorem join (h : Level S J) (s : Bool) (u : ℂ) : Level (total S) (joined S J s u) := by
  have hv := covariant_actions h.spin h.vector
  have ht : Covariant (total S) (u • T (A:=A)) := (doublet u).1.enlarge
    (fun i k => by
      rw [Pi.smul_apply,Ring.lie_def,mul_smul_comm,smul_mul_assoc,← smul_sub,← Ring.lie_def,
        (separate S).symm i k,smul_zero])
  have a := separate S
  have b := separate J
  have hu (q : Triple A) : Apart (u • T (A:=A)) (lift q) := fun i k => by
    rw [Pi.smul_apply,Ring.lie_def,mul_smul_comm,smul_mul_assoc,← smul_sub,← Ring.lie_def,
      separate q i k,smul_zero]
  have hr := shifted_pair Fundamental.spin (lift_covariant h.spin) (doublet u).1 (lift_covariant h.vector)
    (doublet u).2 (lift_residual h.serre) a (hu S) b (hu J)
  refine ⟨?_,?_,?_⟩
  · exact Covariant.union Fundamental.spin (lift_covariant h.spin) a a
  · cases s
    · exact ht.add hv.2
    · exact ht.add hv.1
  · cases s
    · simpa only [joined,total,minus,add_comm (u • T (A:=A)),Bool.false_eq_true,ite_false] using hr.2
    · simpa only [joined,total,plus,add_comm (u • T (A:=A)),ite_true] using hr.1

end Level

/-- A finite-dimensional module with a spin and a level-one vector. -/
structure LevelModule where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  S : Triple (Module.End ℂ V)
  J : Triple (Module.End ℂ V)
  level : Level S J

attribute [instance] LevelModule.group LevelModule.module LevelModule.finite

/-- Two by two matrices of operators act on pairs of vectors. -/
def act (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Block (Module.End ℂ V) ≃ₐ[ℂ] Module.End ℂ (Fin 2 → V) :=
  (endVecAlgEquivMatrixEnd (Fin 2) ℂ ℂ V).symm

theorem act_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (X : Block (Module.End ℂ V))
    (x : Fin 2 → V) (i : Fin 2) : act V X x i = X i 0 (x 0) + X i 1 (x 1) := by
  change ∑ j, X i j (x j) = _
  rw [Fin.sum_univ_two]

namespace LevelModule

/-- The trivial module. -/
def one : LevelModule where
  V := ℂ
  S := 0
  J := 0
  level := Level.zero

/-- The product with a doublet. -/
def step (s : Bool) (u : ℂ) (E : LevelModule) : LevelModule where
  V := Fin 2 → E.V
  S := act E.V ∘ total E.S
  J := act E.V ∘ Level.joined E.S E.J s u
  level := (E.level.join s u).map (act E.V).toAlgHom

/-- A repeated product of doublets. -/
def string : List (Bool × ℂ) → LevelModule
  | [] => one
  | a :: l => step a.1 a.2 (string l)

/-- Homomorphisms commute with the spin and with the level-one vector. -/
structure Hom (E F : LevelModule) where
  map : E.V →ₗ[ℂ] F.V
  spin : ∀ i x, map (E.S i x) = F.S i (map x)
  level : ∀ i x, map (E.J i x) = F.J i (map x)

variable {E F G : LevelModule}

def Hom.comp (g : Hom F G) (f : Hom E F) : Hom E G where
  map := g.map ∘ₗ f.map
  spin i x := by simp [f.spin,g.spin]
  level i x := by simp [f.level,g.level]

private theorem block_map (f : E.V →ₗ[ℂ] F.V) {X : Block (Module.End ℂ E.V)}
    {Y : Block (Module.End ℂ F.V)} (h : ∀ i j x, f (X i j x) = Y i j (f x)) (x : Fin 2 → E.V) :
    f.compLeft (Fin 2) (act E.V X x) = act F.V Y (f.compLeft (Fin 2) x) := by
  funext i
  simp only [LinearMap.compLeft_apply,Function.comp_apply,act_apply,map_add,h]

/-- A homomorphism extends to the products with a doublet. -/
def Hom.step (f : Hom E F) (s : Bool) (u : ℂ) : Hom (E.step s u) (F.step s u) where
  map := f.map.compLeft (Fin 2)
  spin i x := by
    refine block_map f.map (fun a b x => ?_) x
    cases i <;> fin_cases a <;> fin_cases b <;> simp [total,lift,scalar,T,f.spin]
  level i x := by
    refine block_map f.map (fun a b x => ?_) x
    cases s <;> cases i <;> fin_cases a <;> fin_cases b <;>
      simp [Level.joined,plus,minus,twist,lift,scalar,T,f.spin,f.level,two_mul]

theorem Hom.step_surjective {f : Hom E F} (hf : Function.Surjective f.map) (s : Bool) (u : ℂ) :
    Function.Surjective (f.step s u).map := by
  intro y
  choose x hx using fun i => hf (y i)
  exact ⟨x,funext hx⟩

/-- The spin of a product in components. -/
def spinPair (E : LevelModule) (x : Fin 2 → E.V) : Axis → Fin 2 → E.V
  | e => ![E.S e (x 0) + x 1,E.S e (x 1)]
  | f => ![E.S f (x 0),E.S f (x 1) + x 0]
  | h => ![E.S h (x 0) + x 0,E.S h (x 1) - x 1]

theorem step_spin (E : LevelModule) (s : Bool) (u : ℂ) (i : Axis) (x : Fin 2 → E.V) :
    (E.step s u).S i x = E.spinPair x i := by
  change act E.V (total E.S i) x = _
  funext k
  rw [act_apply]
  cases i <;> fin_cases k <;> simp [spinPair,total,lift,scalar,T] <;> abel

/-- The sign of the exchange term for the two orders of a product. -/
def side (s : Bool) : ℂ := if s then 1 else -1

/-- The level-one vector of a product in components. -/
def levelPair (E : LevelModule) (s : Bool) (u : ℂ) (x : Fin 2 → E.V) : Axis → Fin 2 → E.V
  | e => ![u • x 1 + E.J e (x 0) + side s • (E.S e (x 0) - E.S h (x 1)),
      E.J e (x 1) - side s • E.S e (x 1)]
  | f => ![E.J f (x 0) - side s • E.S f (x 0),
      u • x 0 + E.J f (x 1) + side s • (E.S h (x 0) + E.S f (x 1))]
  | h => ![u • x 0 + E.J h (x 0) + (2*side s) • E.S f (x 1),
      -(u • x 1) + E.J h (x 1) - (2*side s) • E.S e (x 0)]

theorem step_level (E : LevelModule) (s : Bool) (u : ℂ) (i : Axis) (x : Fin 2 → E.V) :
    (E.step s u).J i x = E.levelPair s u x i := by
  change act E.V (Level.joined E.S E.J s u i) x = _
  funext k
  rw [act_apply]
  cases s <;> cases i <;> fin_cases k <;>
    simp [levelPair,Level.joined,plus,minus,twist,lift,scalar,T,side,two_mul,two_smul,add_smul] <;> abel

/-- The rapidity of the dual doublet. -/
def displaced (s : Bool) (u : ℂ) : ℂ := u - 2*side s

/-- The contraction with the invariant pairing of two doublets. -/
def contract {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] (Fin 2 → W)) : (Fin 2 → V) →ₗ[ℂ] W :=
  (LinearMap.proj 1 ∘ₗ f) ∘ₗ LinearMap.proj 0 - (LinearMap.proj 0 ∘ₗ f) ∘ₗ LinearMap.proj 1

theorem contract_apply {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] (Fin 2 → W)) (x : Fin 2 → V) : contract f x = f (x 0) 1 - f (x 1) 0 := rfl

theorem contract_ne_zero {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {f : V →ₗ[ℂ] (Fin 2 → W)} (hf : f ≠ 0) : contract f ≠ 0 := by
  intro h
  refine hf (LinearMap.ext fun x => funext fun i => ?_)
  have h₀ := congrArg (fun g => g ![x,0]) h
  have h₁ := congrArg (fun g => g ![0,x]) h
  simp only [contract_apply,LinearMap.zero_apply,Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,
    Pi.zero_apply,sub_zero,zero_sub,neg_eq_zero] at h₀ h₁
  fin_cases i
  · exact h₁
  · exact h₀

private theorem contract_spin {f : E.V →ₗ[ℂ] (Fin 2 → F.V)} (hf : ∀ i y, f (E.S i y) = F.spinPair (f y) i)
    (i : Axis) (x : Fin 2 → E.V) : contract f (E.spinPair x i) = F.S i (contract f x) := by
  cases i <;> simp only [spinPair,contract_apply,Matrix.cons_val_zero,Matrix.cons_val_one,map_add,map_sub,
    Pi.add_apply,Pi.sub_apply,hf] <;> abel

private theorem contract_level {f : E.V →ₗ[ℂ] (Fin 2 → F.V)} {s : Bool} {u : ℂ}
    (hf : ∀ i y, f (E.S i y) = F.spinPair (f y) i) (hg : ∀ i y, f (E.J i y) = F.levelPair s u (f y) i)
    (i : Axis) (x : Fin 2 → E.V) :
    contract f (E.levelPair s (displaced s u) x i) = F.J i (contract f x) := by
  cases i <;> simp only [spinPair,levelPair,contract_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    map_add,map_sub,map_neg,map_smul,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,hf,hg,
    displaced] <;> module

/-- A homomorphism into a product with a doublet gives one from a product with a doublet. -/
def Hom.adjoint {s : Bool} {u : ℂ} (g : Hom E (F.step s u)) : Hom (E.step s (displaced s u)) F where
  map := contract (V:=E.V) (W:=F.V) g.map
  spin i x := (congrArg (contract (V:=E.V) (W:=F.V) g.map) (step_spin E s (displaced s u) i x)).trans
    (contract_spin (fun i y => (g.spin i y).trans (step_spin F s u i (g.map y))) i x)
  level i x := (congrArg (contract (V:=E.V) (W:=F.V) g.map) (step_level E s (displaced s u) i x)).trans
    (contract_level (fun i y => (g.spin i y).trans (step_spin F s u i (g.map y)))
      (fun i y => (g.level i y).trans (step_level F s u i (g.map y))) i x)

end LevelModule
end Fundamental
end Kpz.Yangian.Corrected
