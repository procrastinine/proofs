import Kpz.YangianCorrected.DoubletRegister
import Kpz.YangianCorrected.StepNaturality
import Kpz.YangianCorrected.ScalarFactor
import Kpz.YangianCorrected.DoubletQuotient
import Kpz.YangianCorrected.SpinNatural

/-!
# The fused matrix of a string of doublets

The sites of a string are attached one after the other, on the left or on the
right, each with its own rapidity. The formal matrix of the string is the
ordered product of the formal matrices of its sites.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Fundamental.Braid Symmetric Axis Rotor
attribute [local instance 100] LieRing.ofAssociativeRing

section Image
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (φ : Mat α →⋆ₐ[ℂ] Mat β)

/-- The formal matrix of a register commutes with homomorphisms of the window. -/
theorem formal_image (M : ℕ → Block (Mat α)) (s : ℕ) :
    formal (φ.toAlgHom.mapMatrix ∘ M) s =
      PowerSeries.map (amplify (SymIdx 2 s) φ).toAlgHom.toRingHom (formal M s) := by
  have hd (i : Fin s) : Jet.doublet s (label i) (coefficients (φ.toAlgHom.mapMatrix ∘ M) s i) =
      PowerSeries.map (amplifyLeft (Cfg 2 s) φ).toAlgHom.toRingHom
        (Jet.doublet s (label i) (coefficients M s i)) := by
    ext n : 1
    rw [Jet.doublet,Jet.doublet,PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
    change _ = amplifyLeft (Cfg 2 s) φ _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [coefficients_image,map_smul]
  have hp : Jet.productSeries (coefficients (φ.toAlgHom.mapMatrix ∘ M) s) label =
      PowerSeries.map (amplifyLeft (Cfg 2 s) φ).toAlgHom.toRingHom
        (Jet.productSeries (coefficients M s) label) := by
    rw [Jet.productSeries,Jet.productSeries,map_list_prod,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => hd i)
  ext n : 1
  rw [formal,formal,Jet.compressed,Jet.compressed,PowerSeries.coeff_map,PowerSeries.coeff_mk,
    PowerSeries.coeff_mk,hp,PowerSeries.coeff_map]
  exact contraction_image φ s _

end Image

namespace Strings
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- An operator of one doublet at the site i. -/
def place (i : κ) : Mat (Fin 2) →⋆ₐ[ℂ] Mat (κ → Fin 2) where
  toFun := Spin.site i
  map_one' := Spin.site_one i
  map_mul' := Spin.site_mul i
  map_zero' := by simpa using Spin.site_smul i (0:ℂ) (0 : Block ℂ)
  map_add' := Spin.site_add i
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,Spin.site_smul,Spin.site_one]
  map_star' a := by
    ext x y
    change Spin.site i aᴴ x y = star (Spin.site i a y x)
    rw [Spin.site_apply,Spin.site_apply,star_mul',star_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Matrix.one_apply,Matrix.one_apply]
    split_ifs <;> simp_all

/-- The spin at one site. -/
def spinAt (i : κ) : Triple (Mat (κ → Fin 2)) := fun a => place i ((T a : Block ℂ))

/-- The sites of a string, with the side on which each of them is attached and its rapidity. -/
abbrev Sites (κ : Type) := List (κ × Bool × ℂ)

/-- The total spin of a string. -/
def spins : Sites κ → Triple (Mat (κ → Fin 2))
  | [] => 0
  | a::l => spinAt a.1+spins l

/-- The level-one vector of a string. -/
def levels : Sites κ → Triple (Mat (κ → Fin 2))
  | [] => 0
  | (i,true,u)::l => joint (spinAt i) (u•spinAt i) (spins l) (levels l)
  | (i,false,u)::l => joint (spins l) (levels l) (spinAt i) (u•spinAt i)

variable {l : Sites κ} {i : κ} {s : ℕ}

theorem spinAt_apart {i j : κ} (h : i ≠ j) : Apart (spinAt i) (spinAt j) := fun a b =>
  sub_eq_zero.mpr (Spin.site_commute h _ _).eq

theorem apart_smul {A : Type*} [Ring A] [Algebra ℂ A] {q p : Triple A} (h : Apart q p) (u : ℂ) :
    Apart q (u•p) := fun a b => by
  rw [Pi.smul_apply,lie_smul,h a b,smul_zero]

theorem apart_add {A : Type*} [Ring A] {q p r : Triple A} (h : Apart q p) (h' : Apart q r) :
    Apart q (p+r) := fun a b => by
  rw [Pi.add_apply,lie_add,h a b,h' a b,add_zero]

theorem apart_joint {A : Type*} [Ring A] {o q j p l : Triple A} (h₁ : Apart o q) (h₂ : Apart o j)
    (h₃ : Apart o p) (h₄ : Apart o l) : Apart o (joint q j p l) :=
  apart_add (apart_add h₂ h₄) (h₁.twist h₃)

/-- A site that is not in the string commutes with it. -/
theorem outside (h : ∀ a ∈ l, a.1 ≠ i) : Apart (spinAt i) (spins l) ∧ Apart (spinAt i) (levels l) := by
  induction l with
  | nil => exact ⟨fun a b => lie_zero _,fun a b => lie_zero _⟩
  | cons a l ih =>
    obtain ⟨j,s,u⟩ := a
    have hj := spinAt_apart (Ne.symm (h _ List.mem_cons_self))
    obtain ⟨h₁,h₂⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨apart_add hj h₁,?_⟩
    cases s
    · exact apart_joint h₁ h₂ hj (apart_smul hj u)
    · exact apart_joint hj (apart_smul hj u) h₁ h₂

theorem doublet_solution (u : ℂ) :
    Solution (T : Triple (Block ℂ)) (u•T) (Fundamental.series T (u•T)) := by
  have h := (Level.zero (A:=ℂ)).join true u
  have h₀ : Fundamental.scalar (0:ℂ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fundamental.scalar]
  have h₁ : Fundamental.total (0 : Triple ℂ) = T := by
    funext i
    simp [Fundamental.total,Fundamental.lift,h₀]
  have h₂ : Level.joined (0 : Triple ℂ) 0 true u = u•T := by
    funext i
    cases i <;> simp [Level.joined,plus,Fundamental.lift,twist,h₀]
  rw [h₁,h₂] at h
  refine solution h.spin h.vector (fun d hd _ => ?_) h.serre
  have hs := scalar_of_spin (Y:=d) fun i => sub_eq_zero.mp (hd i)
  have ha : d = d 0 0•1 := by
    conv_lhs => rw [hs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fundamental.scalar]
  rw [ha]
  constructor <;> intro i <;> simp [Ring.lie_def,smul_comm u]

/-- The doublet series at one site. -/
def seriesAt (i : κ) (u : ℂ) : ℕ → Block (Mat (κ → Fin 2)) :=
  (place i).toAlgHom.mapMatrix ∘ Fundamental.series (T : Triple (Block ℂ)) (u•T)

theorem solutionAt (i : κ) (u : ℂ) : Solution (spinAt i) (u•spinAt i) (seriesAt i u) := by
  have h := (doublet_solution u).map (place i).toAlgHom
  have h₂ : (place i).toAlgHom ∘ (u•T : Triple (Block ℂ)) = u•spinAt i :=
    funext fun a => map_smul (place i) u (T a)
  rw [h₂] at h
  exact h

/-- The doublet series of a string. -/
def whole : Sites κ → ℕ → Block (Mat (κ → Fin 2))
  | [] => Fundamental.delta _
  | (i,true,u)::l => Fundamental.convolution (seriesAt i u) (whole l)
  | (i,false,u)::l => Fundamental.convolution (whole l) (seriesAt i u)

theorem solution_nil : Solution (0 : Triple (Mat (κ → Fin 2))) 0 (Fundamental.delta _) := by
  have h₀ : Fundamental.scalar (0 : Mat (κ → Fin 2)) = 0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Fundamental.scalar]
  have hp : plus (0 : Triple (Mat (κ → Fin 2))) 0 = 0 := by
    funext i
    cases i <;> simp [plus,Fundamental.lift,twist,h₀]
  have hq : minus (0 : Triple (Mat (κ → Fin 2))) 0 = 0 := by
    funext i
    cases i <;> simp [minus,Fundamental.lift,twist,h₀]
  have hd : dual (Fundamental.delta (Block (Mat (κ → Fin 2)))) = Fundamental.delta _ := by
    funext n
    cases n with
    | zero => exact sharp_one
    | succ n => simp [dual,Fundamental.shift,Fundamental.delta,sharp_zero]
  refine ⟨⟨rfl,?_,?_⟩,fun n => ?_⟩
  · intro n
    cases n with
    | zero => exact invariant_one _
    | succ n => exact invariant_zero _
  · intro n
    match n with
    | 0 => exact error_one _ _
    | 1 =>
      funext i
      simp [Fundamental.error,solved,applyPair,hp,hq,Fundamental.delta,lag]
    | _+2 => exact error_zero _ _
  · rw [determinant,hd,convolution_left]

/-- The series of a string solves the equations of its spin and level-one vector. -/
theorem solution_string (hl : (l.map Prod.fst).Nodup) : Solution (spins l) (levels l) (whole l) := by
  induction l with
  | nil => exact solution_nil
  | cons a l ih =>
    obtain ⟨i,s,u⟩ := a
    rw [List.map_cons,List.nodup_cons] at hl
    have ho : ∀ a ∈ l, a.1 ≠ i := fun a ha h => hl.1 (List.mem_map.mpr ⟨a,ha,h⟩)
    obtain ⟨h₁,h₂⟩ := outside ho
    have hs := solutionAt i u
    have h₃ : Apart (u•spinAt i) (spins l) := (apart_smul h₁.symm u).symm
    have h₄ : Apart (u•spinAt i) (levels l) := (apart_smul h₂.symm u).symm
    cases s
    · have h := (ih hl.2).combine hs h₁.symm h₃.symm h₂.symm h₄.symm
      rwa [add_comm (spins l)] at h
    · exact hs.combine (ih hl.2) h₁ h₂ h₃ h₄

/-- The product over a string, in the order of its sites. -/
def along {R : Type*} [Monoid R] (g : κ → ℂ → R) : Sites κ → R
  | [] => 1
  | (i,true,u)::l => g i u*along g l
  | (i,false,u)::l => along g l*g i u

theorem map_along {R R' : Type*} [Monoid R] [Monoid R'] (φ : R →* R') (g : κ → ℂ → R) (l : Sites κ) :
    φ (along g l) = along (fun i u => φ (g i u)) l := by
  induction l with
  | nil => exact map_one φ
  | cons a l ih =>
    obtain ⟨i,b,u⟩ := a
    cases b <;> simp [along,ih]

theorem formal_nil (s : ℕ) : formal (Fundamental.delta (Block (Mat (κ → Fin 2)))) s = 1 := by
  have hc (i : Fin s) (n : ℕ) : coefficients (Fundamental.delta (Block (Mat (κ → Fin 2)))) s i n =
      if n = 0 then 1 else 0 := by
    cases n <;> simp [Symmetric.coefficients,physical,dilate,Fundamental.delta]
  have hd (i : Fin s) : Jet.doublet s (label i) (coefficients (Fundamental.delta (Block (Mat (κ → Fin 2)))) s i) = 1 := by
    ext n : 1
    rw [Jet.doublet,PowerSeries.coeff_mk,Finset.sum_eq_single 0 (fun j _ hj => by
      rw [hc,ite_eq_right hj,smul_zero]) (fun h => absurd (Finset.mem_range.mpr n.succ_pos) h),hc]
    rw [pow_zero,PowerSeries.coeff_one,PowerSeries.coeff_one,ite_eq_left rfl]
    split_ifs <;> simp
  have hp : Jet.productSeries (coefficients (Fundamental.delta (Block (Mat (κ → Fin 2)))) s) label = 1 := by
    rw [Jet.productSeries,List.map_congr_left fun i _ => hd i]
    simp
  ext n : 1
  rw [formal,Jet.compressed,PowerSeries.coeff_mk,hp,PowerSeries.coeff_one,PowerSeries.coeff_one]
  split_ifs
  · exact (corner _ s).one
  · exact map_zero _

/-- The formal matrix of a string is the ordered product over its sites. -/
theorem formal_string (hs : 0 < s) (hl : (l.map Prod.fst).Nodup) :
    formal (whole l) s = along (fun i u => formal (seriesAt i u) s) l := by
  induction l with
  | nil => exact formal_nil s
  | cons a l ih =>
    obtain ⟨i,b,u⟩ := a
    rw [List.map_cons,List.nodup_cons] at hl
    have ho : ∀ a ∈ l, a.1 ≠ i := fun a ha h => hl.1 (List.mem_map.mpr ⟨a,ha,h⟩)
    obtain ⟨h₁,h₂⟩ := outside ho
    have h₃ : Apart (u•spinAt i) (spins l) := (apart_smul h₁.symm u).symm
    have h₄ : Apart (u•spinAt i) (levels l) := (apart_smul h₂.symm u).symm
    have hi := solutionAt i u
    have hr := solution_string hl.2
    cases b
    · change formal (Fundamental.convolution (whole l) (seriesAt i u)) s = _
      rw [formal_product (hi.separated hr h₁ h₂ h₃ h₄).flip hi hs,ih hl.2]
      rfl
    · change formal (Fundamental.convolution (seriesAt i u) (whole l)) s = _
      rw [formal_product (hi.separated hr h₁ h₂ h₃ h₄) hr hs,ih hl.2]
      rfl

end Strings
end Kpz.Yangian.Corrected
