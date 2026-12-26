import Kpz.YangianCorrected.DoubletPhase

/-!
# Strings on two-state sites

Each abstract product of doublets is a quotient of the string with the same
rapidities on a set of two-state sites. The quotient map reads the components
of a vector at the sites of the string, one after the other.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Axis
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Strings
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The matrix that reads the component k and extends it as a constant. -/
def reader (k : Fin 2) : Block ℂ := Matrix.of fun _ b => if b = k then 1 else 0

theorem reader_mul (k : Fin 2) (X : Block ℂ) : reader k*X = ∑ b, X k b•reader b := by
  ext i j
  fin_cases j <;> simp [reader,Matrix.mul_apply]

theorem place_reader (i : κ) (k : Fin 2) (x : (κ → Fin 2) → ℂ) (y : κ → Fin 2) :
    (place i (reader k) *ᵥ x) y = x (Function.update y i k) := by
  change ∑ z, Spin.site i (reader k) y z*x z = _
  have h (z : κ → Fin 2) : Spin.site i (reader k) y z = if z = Function.update y i k then 1 else 0 := by
    rw [Spin.site_apply]
    by_cases hz : z = Function.update y i k
    · rw [ite_eq_left hz,hz]
      simp only [reader,Matrix.of_apply,Function.update_self,ite_true,one_mul]
      refine Finset.prod_eq_one fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),Matrix.one_apply_eq]
    · rw [ite_eq_right hz]
      by_cases hi : z i = k
      · obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
        have hji : j ≠ i := by
          rintro rfl
          exact hj (by rw [Function.update_self,hi])
        rw [Function.update_of_ne hji] at hj
        rw [Finset.prod_eq_zero (f:=fun j => (1 : Block ℂ) (y j) (z j)) (Finset.mem_erase.mpr ⟨hji,mem_univ j⟩)
          (Matrix.one_apply_ne hj.symm),mul_zero]
      · simp [reader,hi]
  simp [h]

/-- The components of a vector on the sites, as an element of the abstract product. -/
def read : (l : Sites κ) → ((κ → Fin 2) → ℂ) →ₗ[ℂ] (LevelModule.string (l.map Prod.snd)).V
  | [] => LinearMap.proj (fun _ => 0)
  | (i,_,_)::l => LinearMap.pi fun k => read l ∘ₗ Matrix.mulVecLin (place i (reader k))

/-- The two components at a new site. -/
def parts (l : Sites κ) (i : κ) (x : (κ → Fin 2) → ℂ) : Fin 2 → (LevelModule.string (l.map Prod.snd)).V :=
  fun k => read l (place i (reader k) *ᵥ x)

/-- An operator on the sites acts on the abstract product as a given endomorphism. -/
def Models (l : Sites κ) (Y : Mat (κ → Fin 2)) (Z : Module.End ℂ (LevelModule.string (l.map Prod.snd)).V) : Prop :=
  ∀ x, read l (Y *ᵥ x) = Z (read l x)

namespace Models
variable {l : Sites κ} {Y Y' : Mat (κ → Fin 2)} {Z Z' : Module.End ℂ (LevelModule.string (l.map Prod.snd)).V}

theorem add (h : Models l Y Z) (h' : Models l Y' Z') : Models l (Y+Y') (Z+Z') := fun x => by
  rw [Matrix.add_mulVec,map_add,h x,h' x,LinearMap.add_apply]

theorem sub (h : Models l Y Z) (h' : Models l Y' Z') : Models l (Y-Y') (Z-Z') := fun x => by
  rw [Matrix.sub_mulVec,map_sub,h x,h' x,LinearMap.sub_apply]

theorem smul (h : Models l Y Z) (c : ℂ) : Models l (c•Y) (c•Z) := fun x => by
  rw [Matrix.smul_mulVec,map_smul,h x,LinearMap.smul_apply]

theorem mul (h : Models l Y Z) (h' : Models l Y' Z') : Models l (Y*Y') (Z*Z') := fun x => by
  rw [← Matrix.mulVec_mulVec,h,h' x]
  rfl

theorem zero : Models l 0 0 := fun x => by
  rw [Matrix.zero_mulVec,map_zero]
  rfl

theorem twist {q p : Triple (Mat (κ → Fin 2))} {q' p' : Triple (Module.End ℂ (LevelModule.string (l.map Prod.snd)).V)}
    (h : ∀ a, Models l (q a) (q' a)) (h' : ∀ a, Models l (p a) (p' a)) (a : Axis) :
    Models l (Corrected.twist q p a) (Corrected.twist q' p' a) := by
  cases a
  · exact ((h _).mul (h' _)).sub ((h _).mul (h' _))
  · exact ((h _).mul (h' _)).sub ((h _).mul (h' _))
  · simp only [Corrected.twist,two_mul]
    exact (((h _).mul (h' _)).sub ((h _).mul (h' _))).add (((h _).mul (h' _)).sub ((h _).mul (h' _)))

/-- An operator that commutes with a new site. -/
theorem outer (h : Models l Y Z) {i : κ} (hc : ∀ X, Commute (place i X) Y) (b : Bool) (u : ℂ) :
    Models ((i,b,u)::l) Y (act _ (Fundamental.scalar Z)) := fun x => by
  funext k
  change read l (place i (reader k) *ᵥ (Y *ᵥ x)) = act _ (Fundamental.scalar Z) (parts l i x) k
  rw [Matrix.mulVec_mulVec,(hc _).eq,← Matrix.mulVec_mulVec,h,act_apply]
  fin_cases k <;> simp [Fundamental.scalar,parts]

/-- An operator at the new site. -/
theorem inner (l : Sites κ) (i : κ) (b : Bool) (u : ℂ) (X : Block ℂ) :
    Models ((i,b,u)::l) (place i X) (act _ (X.map (algebraMap ℂ _))) := fun x => by
  funext k
  change read l (place i (reader k) *ᵥ (place i X *ᵥ x)) = act _ (X.map (algebraMap ℂ _)) (parts l i x) k
  rw [Matrix.mulVec_mulVec,← map_mul,reader_mul,map_sum,Fin.sum_univ_two,map_smul,map_smul,
    Matrix.add_mulVec,map_add,Matrix.smul_mulVec,Matrix.smul_mulVec,map_smul,map_smul,act_apply]
  rfl

end Models

theorem block_commute {i j : κ} (h : i ≠ j) (X Y : Block ℂ) : Commute (place i X) (place j Y) :=
  Spin.site_commute h X Y

/-- An operator at a site that is not in the string commutes with it. -/
theorem outside_block {l : Sites κ} {i : κ} (h : ∀ a ∈ l, a.1 ≠ i) (X : Block ℂ) (a : Axis) :
    Commute (place i X) (spins l a) ∧ Commute (place i X) (levels l a) := by
  have hj {q j p m : Triple (Mat (κ → Fin 2))} {Y : Mat (κ → Fin 2)} (h₁ : ∀ a, Commute Y (q a))
      (h₂ : ∀ a, Commute Y (j a)) (h₃ : ∀ a, Commute Y (p a)) (h₄ : ∀ a, Commute Y (m a)) (a : Axis) :
      Commute Y (joint q j p m a) := by
    refine ((h₂ a).add_right (h₄ a)).add_right ?_
    cases a
    · exact ((h₁ _).mul_right (h₃ _)).sub_right ((h₁ _).mul_right (h₃ _))
    · exact ((h₁ _).mul_right (h₃ _)).sub_right ((h₁ _).mul_right (h₃ _))
    · simp only [twist,two_mul]
      exact (((h₁ _).mul_right (h₃ _)).sub_right ((h₁ _).mul_right (h₃ _))).add_right
        (((h₁ _).mul_right (h₃ _)).sub_right ((h₁ _).mul_right (h₃ _)))
  induction l generalizing a with
  | nil => exact ⟨Commute.zero_right _,Commute.zero_right _⟩
  | cons e l ih =>
    obtain ⟨j,b,u⟩ := e
    have hi : i ≠ j := Ne.symm (h _ List.mem_cons_self)
    have h₁ (a : Axis) : Commute (place i X) (spinAt j a) := block_commute hi X _
    have h₂ (a : Axis) : Commute (place i X) ((u•spinAt j) a) := (h₁ a).smul_right u
    have h₃ (a : Axis) := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) a
    refine ⟨(h₁ a).add_right (h₃ a).1,?_⟩
    cases b
    · exact hj (fun a => (h₃ a).1) (fun a => (h₃ a).2) h₁ h₂ a
    · exact hj h₁ h₂ (fun a => (h₃ a).1) (fun a => (h₃ a).2) a

theorem twist_flip {A : Type*} [Ring A] {q p : Triple A} (h : Apart q p) (a : Axis) :
    twist p q a = -twist q p a := by
  have hc (a b : Axis) : q a*p b = p b*q a := sub_eq_zero.mp (h a b)
  cases a <;> simp only [twist,hc,two_mul] <;> abel

/-- The string has the spin and the level-one vector of the abstract product. -/
theorem read_models {l : Sites κ} (hl : (l.map Prod.fst).Nodup) (a : Axis) :
    Models l (spins l a) ((LevelModule.string (l.map Prod.snd)).S a) ∧
      Models l (levels l a) ((LevelModule.string (l.map Prod.snd)).J a) := by
  induction l generalizing a with
  | nil => exact ⟨Models.zero,Models.zero⟩
  | cons e l ih =>
    obtain ⟨i,b,u⟩ := e
    rw [List.map_cons,List.nodup_cons] at hl
    have ho : ∀ a ∈ l, a.1 ≠ i := fun a ha h => hl.1 (List.mem_map.mpr ⟨a,ha,h⟩)
    have h₁ (a : Axis) : Models ((i,b,u)::l) (spinAt i a) (act _ (T a)) := by
      have h := Models.inner l i b u (T a)
      have ht : ((T a : Block ℂ).map (algebraMap ℂ (Module.End ℂ (LevelModule.string (l.map Prod.snd)).V))) = T a := by
        ext m n : 1
        cases a <;> fin_cases m <;> fin_cases n <;> simp [T]
      rwa [ht] at h
    have h₂ (a : Axis) := (ih hl.2 a).1.outer (fun X => (outside_block ho X a).1) b u
    have h₃ (a : Axis) := (ih hl.2 a).2.outer (fun X => (outside_block ho X a).2) b u
    let V := LevelModule.string (l.map Prod.snd)
    have h₄ (a : Axis) : Models ((i,b,u)::l) (twist (spinAt i) (spins l) a) (act V.V (twist T (Fundamental.lift V.S) a)) := by
      have h := Models.twist (l:=(i,b,u)::l) (q':=fun a => act V.V (T a))
        (p':=fun a => act V.V (Fundamental.lift V.S a)) h₁ h₂ a
      have ht : act V.V (twist T (Fundamental.lift V.S) a) =
          twist (fun a => act V.V (T a)) (fun a => act V.V (Fundamental.lift V.S a)) a :=
        Rotor.map_twist (act V.V).toAlgHom.toRingHom _ _ a
      rw [ht]
      exact h
    constructor
    · have h := (h₁ a).add (h₂ a)
      have ht : act V.V (Fundamental.total V.S a) = act V.V (T a)+act V.V (Fundamental.scalar (V.S a)) := map_add _ _ _
      change Models ((i,b,u)::l) (spinAt i a+spins l a) (act V.V (Fundamental.total V.S a))
      rw [ht]
      exact h
    · have hu := (h₁ a).smul u
      cases b
      · have h := ((h₃ a).add hu).sub (h₄ a)
        have ht : act V.V (Level.joined V.S V.J false u a) = act V.V (Fundamental.scalar (V.J a))+
            u•act V.V (T a)-act V.V (twist T (Fundamental.lift V.S) a) := by
          rw [← map_smul,← map_add,← map_sub]
          congr 1
          simp only [Level.joined,minus,Bool.false_eq_true,ite_false,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
            Fundamental.lift]
          abel
        have hs : levels ((i,false,u)::l) a = levels l a+u•spinAt i a-twist (spinAt i) (spins l) a := by
          change levels l a+u•spinAt i a+twist (spins l) (spinAt i) a = _
          rw [twist_flip (outside ho).1,sub_eq_add_neg]
        change Models ((i,false,u)::l) (levels ((i,false,u)::l) a) (act V.V (Level.joined V.S V.J false u a))
        rw [hs,ht]
        exact h
      · have h := (hu.add (h₃ a)).add (h₄ a)
        have ht : act V.V (Level.joined V.S V.J true u a) = u•act V.V (T a)+
            act V.V (Fundamental.scalar (V.J a))+act V.V (twist T (Fundamental.lift V.S) a) := by
          rw [← map_smul,← map_add,← map_add]
          congr 1
          simp only [Level.joined,plus,ite_true,Pi.add_apply,Pi.smul_apply,Fundamental.lift]
          abel
        change Models ((i,true,u)::l) (levels ((i,true,u)::l) a) (act V.V (Level.joined V.S V.J true u a))
        rw [ht]
        exact h

/-- Every vector of the abstract product comes from a vector that is constant at the other sites. -/
theorem read_constant (l : Sites κ) (hl : (l.map Prod.fst).Nodup) (v : (LevelModule.string (l.map Prod.snd)).V) :
    ∃ x, (∀ i, (∀ a ∈ l, a.1 ≠ i) → ∀ y k, x (Function.update y i k) = x y) ∧ read l x = v := by
  induction l with
  | nil => exact ⟨fun _ => v,fun _ _ _ _ => rfl,rfl⟩
  | cons e l ih =>
    obtain ⟨i,b,u⟩ := e
    rw [List.map_cons,List.nodup_cons] at hl
    have ho : ∀ a ∈ l, a.1 ≠ i := fun a ha h => hl.1 (List.mem_map.mpr ⟨a,ha,h⟩)
    let w : Fin 2 → (LevelModule.string (l.map Prod.snd)).V := v
    choose x hx hv using fun k => ih hl.2 (w k)
    refine ⟨fun y => x (y i) y,fun j hj y k => ?_,?_⟩
    · have hji : i ≠ j := hj _ List.mem_cons_self
      change x (Function.update y j k i) (Function.update y j k) = x (y i) y
      rw [Function.update_of_ne hji]
      exact hx _ j (fun a ha => hj a (List.mem_cons_of_mem _ ha)) y k
    · funext k
      change read l (place i (reader k) *ᵥ fun y => x (y i) y) = w k
      rw [← hv k]
      congr 1
      funext y
      rw [place_reader,Function.update_self]
      exact hx k i ho y k

theorem read_surjective {l : Sites κ} (hl : (l.map Prod.fst).Nodup) : Function.Surjective (read l) := fun v => by
  obtain ⟨x,-,hx⟩ := read_constant l hl v
  exact ⟨x,hx⟩

end Strings
end Kpz.Yangian.Corrected
