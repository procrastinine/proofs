import Kpz.YangianCorrected.RotorRegister

/-!
# The class of a window matrix

If the matrices of a window follow the rotors of a family of probes, then their
classes modulo small operators are the action of one matrix of determinant one
with commuting entries. The class does not depend on the rapidities of the
strings that cover the window.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

section Constant
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {ω ν μ : Type} [Fintype ω] [Fintype ν]

theorem constant_mul (q : Matrix ω ν ℂ) (X : Matrix ν μ A) (x : ω) (z : μ) :
    ((Turn.constant q : Matrix ω ν A)*X) x z = ∑ k, q x k•X k z := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => (Algebra.smul_def _ _).symm

theorem mul_constant (X : Matrix ω ν A) (p : Matrix ν μ ℂ) (x : ω) (z : μ) :
    (X*(Turn.constant p : Matrix ν μ A)) x z = ∑ k, p k z•X x k := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def,Algebra.commutes]
  rfl

/-- A matrix between two constant matrices. -/
def sandwich (q : Matrix ω ν ℂ) (R : Matrix ν ν A) (p : Matrix ν ω ℂ) : Matrix ω ω A :=
  (Turn.constant q : Matrix ω ν A)*R*(Turn.constant p : Matrix ν ω A)

theorem sandwich_map (f : A →ₐ[ℂ] B) (q : Matrix ω ν ℂ) (R : Matrix ν ν A) (p : Matrix ν ω ℂ) :
    (sandwich q R p).map f = sandwich q (R.map f) p := by
  have h {m n : Type} (X : Matrix m n ℂ) : (Turn.constant X : Matrix m n A).map f = Turn.constant X := by
    ext x y
    exact f.commutes _
  rw [sandwich,Matrix.map_mul,Matrix.map_mul,h,h]
  rfl

end Constant

section Spot
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A two by two matrix over any ring at one site. -/
def spot {A : Type*} [Ring A] (i : κ) (X : Block A) : Matrix (κ → Fin 2) (κ → Fin 2) A :=
  Matrix.of fun x y => if y = Function.update x i (y i) then X (x i) (y i) else 0

theorem spot_map {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (i : κ) (X : Block A) :
    (spot i X).map f = spot i (X.map f) := by
  ext x y
  simp only [spot,Matrix.map_apply,Matrix.of_apply]
  split_ifs
  · rfl
  · exact map_zero f

theorem site_factor {C : Type*} [CommRing C] (i : κ) (x y : κ → Fin 2) :
    ∏ j ∈ univ.erase i, (1 : Block C) (x j) (y j) = if y = Function.update x i (y i) then 1 else 0 := by
  split_ifs with h
  · refine Finset.prod_eq_one fun j hj => ?_
    rw [h,Function.update_of_ne (Finset.ne_of_mem_erase hj),Matrix.one_apply_eq]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    have hji : j ≠ i := by
      rintro rfl
      exact hj (by rw [Function.update_self])
    rw [Function.update_of_ne hji] at hj
    exact Finset.prod_eq_zero (f:=fun j => (1 : Block C) (x j) (y j)) (Finset.mem_erase.mpr ⟨hji,mem_univ j⟩)
      (Matrix.one_apply_ne hj.symm)

theorem spot_site {C : Type*} [CommRing C] (i : κ) (X : Block C) : spot i X = Spin.site i X := by
  ext x y
  rw [Spin.site_apply,site_factor]
  simp only [spot,Matrix.of_apply]
  split_ifs <;> simp

/-- The ordered product of one matrix over all sites. -/
theorem along_site {C : Type*} [CommRing C] (X : Block C) {l : Sites κ} (hl : (l.map Prod.fst).Nodup)
    (hf : ∀ i, i ∈ l.map Prod.fst) : along (fun i _ => Spin.site i X) l = Spin.tensor fun _ => X := by
  have h : along (fun i _ => Spin.site i X) l = Spin.tensor fun i => if i ∈ l.map Prod.fst then X else 1 := by
    clear hf
    induction l with
    | nil =>
      have : (fun i : κ => if i ∈ List.map Prod.fst ([] : Sites κ) then X else 1) = 1 := by
        funext i
        simp
      rw [this,Spin.tensor_one]
      rfl
    | cons a l ih =>
      obtain ⟨i,b,u⟩ := a
      rw [List.map_cons,List.nodup_cons] at hl
      have h₁ : Pi.mulSingle i X*(fun i => if i ∈ l.map Prod.fst then X else 1) =
          fun j => if j ∈ ((i,b,u)::l).map Prod.fst then X else 1 := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.mul_apply,Pi.mulSingle_eq_same,ite_eq_right hl.1,mul_one,List.map_cons,List.mem_cons,
            true_or,ite_true]
        · simp only [Pi.mul_apply,Pi.mulSingle_eq_of_ne hj,one_mul,List.map_cons,List.mem_cons,hj,false_or]
      have h₂ : (fun i => if i ∈ l.map Prod.fst then X else 1)*Pi.mulSingle i X =
          fun j => if j ∈ ((i,b,u)::l).map Prod.fst then X else 1 := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.mul_apply,Pi.mulSingle_eq_same,ite_eq_right hl.1,one_mul,List.map_cons,List.mem_cons,
            true_or,ite_true]
        · simp only [Pi.mul_apply,Pi.mulSingle_eq_of_ne hj,mul_one,List.map_cons,List.mem_cons,hj,false_or]
      cases b
      · change along (fun i _ => Spin.site i X) l*Spin.site i X = _
        rw [ih hl.2,Spin.site,← Spin.tensor_mul,h₂]
      · change Spin.site i X*along (fun i _ => Spin.site i X) l = _
        rw [ih hl.2,Spin.site,← Spin.tensor_mul,h₁]
  rw [h]
  congr 1
  funext i
  exact ite_eq_left (hf i)

variable {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω]

/-- An operator on the registers and a window, as a matrix over the operators on the registers. -/
def blocks : PairM α ω →ₐ[ℂ] Matrix ω ω (Mat α) where
  toFun M := Matrix.of fun x y => Matrix.of fun a b => M (a,x) (b,y)
  map_one' := by
    ext x y a b
    by_cases h : x = y <;> simp [Matrix.one_apply,h]
  map_mul' M N := by
    ext x y a b
    simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]
    exact Finset.sum_comm
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' z := by
    ext x y a b
    by_cases h : x = y <;> simp [Algebra.algebraMap_eq_smul_one,Matrix.one_apply,h]

theorem blocks_norm [Nonempty α] (M : PairM α ω) (x y : ω) : ‖blocks M x y‖ ≤ ‖M‖ :=
  ThermalVertex.norm_entry x y M

/-- Maps of the window that do not touch the registers. -/
theorem blocks_sandwich {ν : Type} [Fintype ν] [DecidableEq ν] (q : Matrix ω ν ℂ) (R : PairM α ν)
    (p : Matrix ν ω ℂ) : blocks (((1 : Mat α) ⊗ₖ q)*R*((1 : Mat α) ⊗ₖ p)) =
      sandwich q (blocks R) p := by
  ext x y a b
  have h₁ (a : α) (x : ω) (c : α) (z : ν) : (((1 : Mat α) ⊗ₖ q)*R) (a,x) (c,z) = ∑ k, q x k*R (a,k) (c,z) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single a]
    · simp
    · intro d _ hd
      simp [Matrix.one_apply_ne hd.symm]
    · exact fun h => absurd (mem_univ a) h
  have h₂ : (((1 : Mat α) ⊗ₖ q)*R*((1 : Mat α) ⊗ₖ p)) (a,x) (b,y) = ∑ z, (∑ k, q x k*R (a,k) (b,z))*p z y := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
    · simp [h₁]
    · intro d _ hd
      simp [Matrix.one_apply_ne hd]
    · exact fun h => absurd (mem_univ b) h
  change (((1 : Mat α) ⊗ₖ q)*R*((1 : Mat α) ⊗ₖ p)) (a,x) (b,y) = _
  rw [h₂,sandwich,mul_constant,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [constant_mul,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,mul_comm]
  rfl

theorem blocks_place (i : κ) (X : Block (Mat α)) :
    blocks (amplify α (Strings.place i) (flatten X)) = spot i X := by
  ext x y a b
  change Spin.site i (Matrix.of fun j k => X j k a b) x y = (spot i X) x y a b
  rw [Spin.site_apply,site_factor]
  simp only [spot,Matrix.of_apply]
  split_ifs <;> simp

theorem blocks_ribbon {K δ : ℝ} (G : Rotor α K δ) (l : Sites κ) :
    blocks (G.ribbon l) = along (fun i u => spot i (G.at' (Complex.I*u/2))) l := by
  have h := map_along (blocks (α:=α) (ω:=κ → Fin 2)).toRingHom.toMonoidHom
    (fun (i : κ) (u : ℂ) => amplify α (Strings.place i) (flatten (G.at' (Complex.I*u/2)))) l
  refine h.trans ?_
  congr 1
  funext i u
  exact blocks_place i _

end Spot

namespace Probe
variable {K : ℝ} {h : ℕ}

/-- An operator below the accuracy of the estimates is regular. -/
theorem Tame.of_norm {x : Probe K h} {E : Mat x.α} {e : ℝ} (he : ‖E‖ ≤ e*(x.δ*x.δ^h)) : x.Tame (2*e) E := by
  have hd : 0 < x.δ^h := pow_pos x.pos h
  have hx := x.pos
  have he₀ : 0 ≤ e := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans he) (by positivity)
  have h₁ : x.δ^h ≤ 1 := pow_le_one₀ hx.le x.small
  have h₂ : ‖E‖ ≤ e*x.δ^h := he.trans (by
    have := mul_le_of_le_one_left hd.le x.small
    gcongr)
  have h₃ : ‖E‖ ≤ e*x.δ := he.trans (by
    have := mul_le_of_le_one_right hx.le h₁
    gcongr)
  have hF := normalizedHS_nonneg x.F
  refine ⟨h₂.trans (by nlinarith),(Rotor.lie_hs_trivial _ _).trans ?_,fun i j => ?_⟩
  · have h₄ := mul_le_mul_of_nonneg_right h₂ hF
    have h₅ : x.δ^h*normalizedHS x.F ≤ x.load := le_add_of_nonneg_left (Rotor.drift_nonneg _ _)
    have h₆ := mul_le_mul_of_nonneg_left h₅ he₀
    nlinarith
  · have h₄ : ‖x.G.at' 0 i j‖ ≤ 1 := (Rotor.block_norm _ i j).trans (by simpa using x.G.at_norm hx.le 0)
    have h₅ := mul_le_mul h₄ h₃ (norm_nonneg _) zero_le_one
    have h₆ := mul_le_mul h₃ h₄ (norm_nonneg _) (by positivity)
    rw [Ring.lie_def]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans h₅) ((norm_mul_le _ _).trans h₆)).trans_eq ?_)
    ring

variable {I : Type*} (P : I → Probe K h)

/-- The rotation of the quotient ring. -/
def turn (b : Bool) (hK : 0 ≤ K) : Turn (Reduced P b) where
  r := rotation P b hK 0
  commute := rotation_commute P b hK 0
  det := (rotation_constant P b hK).2.1

end Probe

namespace StringAtlas
open Probe
variable {ω : Type} [Fintype ω] [DecidableEq ω] {S J : Triple (Mat ω)} {W : StringAtlas S J}
  {K : ℝ} {h : ℕ}

/-- A matrix that follows a rotor is a sum over the charts. -/
theorem Follows.expand {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ C ε : ℝ} {G : Rotor α K δ}
    {M : PairM α ω} (hM : W.Follows G C ε M) : ∃ φ : W.atlas.E → ℂ,
    (∀ e, ‖φ e-1‖ ≤ Real.exp (C*δ)-1) ∧ ‖M-∑ e, φ e•(((1 : Mat α) ⊗ₖ W.q e)*G.ribbon (W.sites e)*
      ((1 : Mat α) ⊗ₖ (W.atlas.chart e).p))‖ ≤
      Real.exp ((C+W.weight)*δ)*ε*∑ e, ‖(W.atlas.chart e).p‖ := by
  choose φ h₁ h₂ using hM.chart
  refine ⟨φ,h₁,?_⟩
  have h₃ : M = ∑ e, M*((1 : Mat α) ⊗ₖ W.q e)*((1 : Mat α) ⊗ₖ (W.atlas.chart e).p) := by
    have h₄ (e : W.atlas.E) : M*((1 : Mat α) ⊗ₖ W.q e)*((1 : Mat α) ⊗ₖ (W.atlas.chart e).p) =
        M*((1 : Mat α) ⊗ₖ ((W.atlas.chart e).q*(W.atlas.chart e).p)) := by
      rw [Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul]
      rfl
    have h₅ : ∑ e, (1 : Mat α) ⊗ₖ ((W.atlas.chart e).q*(W.atlas.chart e).p) = 1 := by
      have h₆ := map_sum (siteStar α ω) (fun e => (W.atlas.chart e).q*(W.atlas.chart e).p) univ
      rw [W.atlas.covers,map_one] at h₆
      exact h₆.symm
    rw [Finset.sum_congr rfl fun e _ => h₄ e,← Matrix.mul_sum,h₅,Matrix.mul_one]
  have h₄ : M-∑ e, φ e•(((1 : Mat α) ⊗ₖ W.q e)*G.ribbon (W.sites e)*((1 : Mat α) ⊗ₖ (W.atlas.chart e).p)) =
      ∑ e, (M*((1 : Mat α) ⊗ₖ W.q e)-φ e•(((1 : Mat α) ⊗ₖ W.q e)*G.ribbon (W.sites e)))*
        ((1 : Mat α) ⊗ₖ (W.atlas.chart e).p) := by
    conv_lhs => rw [h₃]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [Matrix.sub_mul,Matrix.smul_mul]
  rw [h₄,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => (Matrix.l2_opNorm_mul _ _).trans ?_)
  exact mul_le_mul (h₂ e) (norm_constant _) (norm_nonneg _) ((norm_nonneg _).trans (h₂ e))

variable {I : Type*} {P : I → Probe K h}

theorem along_map {A B : Type*} [Ring A] [Ring B] (f : A →+* B) {κ : Type} [Fintype κ] [DecidableEq κ]
    (X : ℂ → Block A) (l : Sites κ) :
    (along (fun i u => spot i (X u)) l).map f = along (fun i u => spot i ((X u).map f)) l := by
  have h := map_along (f.mapMatrix (m:=κ → Fin 2)).toMonoidHom (fun (i : κ) (u : ℂ) => spot i (X u)) l
  refine h.trans ?_
  congr 1
  funext i u
  exact spot_map f i (X u)

/-- A string whose matrices all have the same class. -/
theorem along_class {A Q : Type*} [Ring A] [Ring Q] [Algebra ℂ Q] (f : A →+* Q) (t : Turn Q) {X : ℂ → Block A}
    (hX : ∀ u, (X u).map f = t.r) {κ : Type} [Fintype κ] [DecidableEq κ] {l : Sites κ}
    (hl : (l.map Prod.fst).Nodup) (hf : ∀ i, i ∈ l.map Prod.fst) :
    (along (fun i u => spot i (X u)) l).map f = (Spin.tensor fun _ => t.matrix).map t.entries.val := by
  have h (u : ℂ) : (X u).map f = t.matrix.map t.entries.val.toRingHom := hX u
  rw [along_map]
  simp only [h]
  rw [← along_map t.entries.val.toRingHom (fun _ => t.matrix)]
  simp only [spot_site]
  rw [along_site _ hl hf]
  rfl

/-- The rotation on one chart. -/
def wind {Q : Type*} [Ring Q] [Algebra ℂ Q] (t : Turn Q) (W : StringAtlas S J) (e : W.atlas.E) : Matrix ω ω Q :=
  sandwich (W.q e) ((Spin.tensor fun _ => t.matrix).map t.entries.val) (W.atlas.chart e).p

theorem strip_class {A Q : Type*} [Ring A] [Algebra ℂ A] [Ring Q] [Algebra ℂ Q] (f : A →ₐ[ℂ] Q) (t : Turn Q)
    {X : ℂ → Block A} (hX : ∀ u, (X u).map f = t.r) (e : W.atlas.E) :
    (sandwich (W.q e) (along (fun i u => spot i (X u)) (W.sites e)) (W.atlas.chart e).p).map f = wind t W e := by
  rw [sandwich_map,wind]
  congr 1
  exact along_class f.toRingHom t hX (W.nodup e) (W.full e)

theorem map_combination {A Q : Type*} [Ring A] [Algebra ℂ A] [Ring Q] [Algebra ℂ Q] (f : A →ₐ[ℂ] Q) {E : Type*}
    [Fintype E] (Φ S : E → A) (F : A) : f (∑ e, Φ e*S e+F) = ∑ e, f (Φ e)*f (S e)+f F := by
  rw [map_add,map_sum]
  simp only [map_mul]

/-- A chart of the window over the algebra of families. -/
def strip (P : I → Probe K h) (hK : 0 ≤ K) (W : StringAtlas S J) (e : W.atlas.E) : Matrix ω ω (tame P) :=
  sandwich (W.q e) (along (fun i u => spot i (field P hK (Complex.I*u/2))) (W.sites e)) (W.atlas.chart e).p

theorem strip_member (hK : 0 ≤ K) (e : W.atlas.E) (t : I) : (strip P hK W e).map (member P t) =
    blocks (((1 : Mat (P t).α) ⊗ₖ W.q e)*(P t).G.ribbon (W.sites e)*((1 : Mat (P t).α) ⊗ₖ (W.atlas.chart e).p)) := by
  rw [blocks_sandwich,blocks_ribbon,strip,sandwich_map]
  congr 1
  exact along_map (member P t).toRingHom _ _

theorem turn_field (b : Bool) (hK : 0 ≤ K) (u : ℂ) :
    rotation P b hK (Complex.I*u/2) = (turn P b hK).r := (rotation_constant P b hK).1 (Complex.I*u/2)

theorem strip_reduce (b : Bool) (hK : 0 ≤ K) (e : W.atlas.E) : (strip P hK W e).map (reduce P b) = wind (turn P b hK) W e :=
  strip_class (reduce P b) (turn P b hK) (turn_field b hK) e

/-- The action of a rotation as a sum over the charts. -/
theorem act_sandwich {Q : Type*} [Ring Q] [Algebra ℂ Q] (t : Turn Q) (A : Spin.Atlas S) :
    t.act A = ∑ e, sandwich (A.chart e).q ((Spin.tensor fun _ => t.matrix).map t.entries.val) (A.chart e).p := by
  have h (e : A.E) : sandwich (A.chart e).q ((Spin.tensor fun _ => t.matrix).map t.entries.val) (A.chart e).p =
      (Spin.extend t.entries (A.chart e).q*Spin.tensor (fun _ => t.matrix)*
        Spin.extend t.entries (A.chart e).p).map t.entries.val := by
    rw [Matrix.map_mul,Matrix.map_mul,Turn.constant_val,Turn.constant_val]
    rfl
  rw [Finset.sum_congr rfl fun e _ => h e]
  ext x y
  rw [Turn.act,Spin.Atlas.action,Matrix.map_apply,Matrix.sum_apply,Matrix.sum_apply,map_sum]
  rfl

theorem combination_act {A Q : Type*} [Ring A] [Algebra ℂ A] [Ring Q] [Algebra ℂ Q] (f : A →ₐ[ℂ] Q) (t : Turn Q)
    (Φ : W.atlas.E → A) (T : W.atlas.E → Matrix ω ω A) (F : ω → ω → A) (h₁ : ∀ e, f (Φ e-1) = 0)
    (h₂ : ∀ e, (T e).map f = wind t W e)
    (h₃ : ∀ x y, f (F x y) = 0) : (Matrix.of fun x y => ∑ e, Φ e*T e x y+F x y).map f = t.act W.atlas := by
  have h₄ (e : W.atlas.E) : f (Φ e) = 1 := by
    have := h₁ e
    rwa [map_sub,map_one,sub_eq_zero] at this
  ext1 x y
  rw [act_sandwich,Matrix.sum_apply,Matrix.map_apply,Matrix.of_apply,map_combination,h₃,add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [h₄,one_mul]
  exact congrFun (congrFun (h₂ e) x) y

/-- The matrices of a window have, up to small operators, the action of one rotation as entries. -/
theorem window_class {C : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {U : ∀ t, PairM (P t).α ω}
    (hU : ∀ t, W.Follows (P t).G C (C*((P t).δ*(P t).δ^h)) (U t)) :
    ∃ Y : Matrix ω ω (tame P), (∀ t, Y.map (member P t) = blocks (U t)) ∧
      ∀ b, Y.map (reduce P b) = (turn P b hK).act W.atlas := by
  choose φ h₁ h₂ using fun t => (hU t).expand
  let V (t : I) (e : W.atlas.E) : PairM (P t).α ω :=
    ((1 : Mat (P t).α) ⊗ₖ W.q e)*(P t).G.ribbon (W.sites e)*((1 : Mat (P t).α) ⊗ₖ (W.atlas.chart e).p)
  let R (t : I) : PairM (P t).α ω := U t-∑ e, φ t e•V t e
  let D := Real.exp (C+W.weight)*C*∑ e, ‖(W.atlas.chart e).p‖
  have hw := W.weight_total
  have hR (t : I) (x y : ω) : ‖blocks (R t) x y‖ ≤ D*((P t).δ*(P t).δ^h) := by
    have hδ := (P t).pos
    refine (blocks_norm _ x y).trans ((h₂ t).trans ?_)
    have h₃ : Real.exp ((C+W.weight)*(P t).δ) ≤ Real.exp (C+W.weight) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (P t).small)
    calc _ ≤ Real.exp (C+W.weight)*(C*((P t).δ*(P t).δ^h))*∑ e, ‖(W.atlas.chart e).p‖ := by gcongr
      _ = _ := by simp only [D]; ring
  have hφ (t : I) (e : W.atlas.E) : ‖φ t e-1‖ ≤ C*Real.exp C*(P t).δ := by
    have hδ := (P t).pos
    have h₃ := Real.add_one_le_exp (-(C*(P t).δ))
    have h₄ := mul_le_mul_of_nonneg_right h₃ (Real.exp_nonneg (C*(P t).δ))
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h₄
    have h₅ : Real.exp (C*(P t).δ) ≤ Real.exp C := Real.exp_le_exp.mpr (mul_le_of_le_one_right hC (P t).small)
    calc _ ≤ _ := h₁ t e
      _ ≤ C*(P t).δ*Real.exp (C*(P t).δ) := by linarith
      _ ≤ C*(P t).δ*Real.exp C := by gcongr
      _ = _ := by ring
  have hφ' (t : I) (e : W.atlas.E) : ‖φ t e‖ ≤ C*Real.exp C+1 := by
    have h₃ := norm_le_norm_sub_add (φ t e) 1
    rw [norm_one] at h₃
    have h₄ : C*Real.exp C*(P t).δ ≤ C*Real.exp C := mul_le_of_le_one_right (by positivity) (P t).small
    linarith [hφ t e]
  let Φ (e : W.atlas.E) : tame P := ⟨fun t => φ t e•1,_,fun t => (Tame.scalar _).mono (hφ' t e)⟩
  let F (x y : ω) : tame P := ⟨fun t => blocks (R t) x y,_,fun t => Tame.of_norm (hR t x y)⟩
  refine ⟨Matrix.of fun x y => ∑ e, Φ e*strip P hK W e x y+F x y,fun t => ?_,fun b => ?_⟩
  · ext1 x y
    have h₃ (e : W.atlas.E) : member P t (Φ e)*member P t (strip P hK W e x y) = φ t e•blocks (V t e) x y := by
      have h₄ : member P t (strip P hK W e x y) = blocks (V t e) x y := congrFun (congrFun (strip_member hK e t) x) y
      have h₅ : member P t (Φ e) = φ t e•(1 : Mat (P t).α) := rfl
      rw [h₄,h₅,smul_mul_assoc,one_mul]
    have h₄ : blocks (U t) = ∑ e, φ t e•blocks (V t e)+blocks (R t) := by
      simp only [R]
      rw [map_sub,map_sum]
      simp only [map_smul]
      abel
    refine (map_combination (member P t) Φ (fun e => strip P hK W e x y) (F x y)).trans ?_
    rw [Finset.sum_congr rfl fun e _ => h₃ e,h₄,Matrix.add_apply,Matrix.sum_apply]
    rfl
  · refine combination_act (reduce P b) (turn P b hK) Φ (strip P hK W) F (fun e => ?_)
      (strip_reduce b hK) (fun x y => ?_)
    · refine reduce_zero P b (C:=C*Real.exp C) fun t => ?_
      have h₄ : (Φ e-1 : tame P).1 t = (φ t e-1)•(1 : Mat (P t).α) := by
        rw [sub_smul,one_smul]
        rfl
      rw [h₄]
      refine Small.scalar ((hφ t e).trans ?_)
      exact mul_le_mul_of_nonneg_left ((P t).le_rate b) (by positivity)
    · have hD : 0 ≤ D := by positivity
      refine reduce_zero P b (C:=2*D) fun t => Small.of_norm ((hR t x y).trans ?_)
      have h₆ := mul_le_mul_of_nonneg_right ((P t).le_rate b) (pow_nonneg (P t).pos.le h)
      calc _ ≤ D*((P t).rate b*(P t).δ^h) := mul_le_mul_of_nonneg_left h₆ hD
        _ = _ := by ring

end StringAtlas
end Kpz.Yangian.Corrected
