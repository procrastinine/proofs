import Kpz.YangianCorrected.RotorJoin

/-!
# Reading the rotation from a window

A pair of operators on the window that transforms like a doublet is turned by
the rotation itself. An operator on the registers that almost commutes with
the turned pair therefore almost commutes with every entry of the rotation.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Two operators on a window that transform like the components of a doublet. -/
structure Pointer {ω : Type} [Fintype ω] [DecidableEq ω] (S : Triple (Mat ω)) where
  D : Fin 2 → Mat ω
  turned : ∀ a j, S a*D j = D j*S a+∑ i, (Fundamental.T a : Block ℂ) i j•D i
  dual : Fin 2 → Mat ω
  pairing : ∀ i j, ∑ x, ∑ y, dual i x y*D j x y = if i = j then 1 else 0

namespace Pointer
variable {ω : Type} [Fintype ω] [DecidableEq ω] {S : Triple (Mat ω)} (p : Pointer S)

theorem sum_unit {A : Type*} [AddCommMonoid A] (f : (Unit → Fin 2) → A) : ∑ x, f x = f (fun _ => 0)+f fun _ => 1 := by
  rw [← Equiv.sum_comp (Equiv.funUnique Unit (Fin 2)).symm,Fin.sum_univ_two]
  rfl

/-- The identification of a doublet with its two states. -/
def read : Matrix (Fin 2) (Unit → Fin 2) ℂ := Matrix.of fun i x => if x () = i then 1 else 0

/-- The doublet on its own two states. -/
def doublet : Spin.Atlas (Fundamental.T : Triple (Block ℂ)) where
  E := Unit
  chart _ :=
    { κ := Unit
      q := read
      p := readᵀ
      source := fun a => by
        ext i x
        rw [Matrix.mul_apply,Matrix.mul_apply,sum_unit,Fin.sum_univ_two]
        simp only [Spin.whole,Finset.univ_unique,Finset.sum_singleton,Spin.site_apply,read,Matrix.transpose_apply,Matrix.of_apply,
          Finset.erase_singleton,Finset.prod_empty]
        generalize h : x () = k
        fin_cases i <;> fin_cases k <;> simp
      target := fun a => by
        ext x i
        rw [Matrix.mul_apply,Matrix.mul_apply,sum_unit,Fin.sum_univ_two]
        simp only [Spin.whole,Finset.univ_unique,Finset.sum_singleton,Spin.site_apply,read,Matrix.transpose_apply,Matrix.of_apply,
          Finset.erase_singleton,Finset.prod_empty]
        generalize h : x () = k
        fin_cases i <;> fin_cases k <;> simp }
  covers := by
    ext i j
    rw [Fintype.sum_unique,Matrix.mul_apply,sum_unit]
    fin_cases i <;> fin_cases j <;> simp [read]

theorem doublet_action {C : Type*} [CommRing C] [Algebra ℂ C] (a : Block C) : doublet.action a = a := by
  ext i j
  change (∑ _e : Unit, Spin.extend C read*Spin.tensor (fun _ : Unit => a)*Spin.extend C readᵀ) i j = _
  rw [Fintype.sum_unique,Matrix.mul_apply,sum_unit,Matrix.mul_apply,Matrix.mul_apply,sum_unit,sum_unit]
  fin_cases i <;> fin_cases j <;> simp [read,Spin.tensor]

/-- The pair as one map from the window with an additional doublet. -/
def merge : Matrix ω (ω × Fin 2) ℂ := Matrix.of fun x y => p.D y.2 x y.1

theorem merge_natural (a : Axis) : S a*p.merge = p.merge*Spin.pairSpin S Fundamental.T a := by
  ext x ⟨y,j⟩
  have h := congrFun (congrFun (p.turned a j) x) y
  rw [Matrix.mul_apply] at h ⊢
  refine h.trans ?_
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Spin.pairSpin,Matrix.add_apply,kronecker_apply,mul_add,Finset.sum_add_distrib,Matrix.one_apply,merge,Matrix.of_apply]
  congr 1
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]

/-- The rotation turns the pair by its own matrix. -/
theorem act_merge {C : Type*} [CommRing C] [Algebra ℂ C] (A : Spin.Atlas S) {a : Block C}
    (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1) (j : Fin 2) :
    A.action a*Spin.extend C (p.D j) = ∑ i, a i j•(Spin.extend C (p.D i)*A.action a) := by
  have h := (A.pair doublet).natural A ha p.merge_natural
  rw [A.pair_action doublet,doublet_action] at h
  ext x y
  have hh := congrFun (congrFun h x) (y,j)
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm] at hh
  rw [Matrix.mul_apply,Matrix.sum_apply]
  refine Eq.trans ?_ (hh.symm.trans ?_)
  · rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_apply,Matrix.mul_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Matrix.map_apply,merge,Matrix.of_apply,kronecker_apply,smul_eq_mul]
    ring

/-- The turned pair, written with the inverse of the rotation. -/
theorem act_turned {C : Type*} [CommRing C] [Algebra ℂ C] (A : Spin.Atlas S) {a : Block C}
    (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1) (i : Fin 2) :
    Spin.extend C (p.D i)*A.action a = A.action a*∑ j, sharp a j i•Spin.extend C (p.D j) := by
  have h₀ := p.act_merge A ha 0
  have h₁ := p.act_merge A ha 1
  rw [Fin.sum_univ_two] at h₀ h₁
  rw [Fin.sum_univ_two,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,h₀,h₁,sharp_apply]
  have e (u v w z x y : C) (X Y : Matrix ω ω C) : u•(v•X+w•Y)+x•(y•X+z•Y) = (u*v+x*y)•X+(u*w+x*z)•Y := by
    module
  fin_cases i
  · simp only [Fin.zero_eta,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_fin_one]
    rw [e,show a 1 1*a 0 0+-a 1 0*a 0 1 = 1 by rw [← ha]; ring,show a 1 1*a 1 0+-a 1 0*a 1 1 = 0 by ring,one_smul,
      zero_smul,add_zero]
  · simp only [Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_fin_one]
    rw [e,show -a 0 1*a 0 0+a 0 0*a 0 1 = 0 by ring,show -a 0 1*a 1 0+a 0 0*a 1 1 = 1 by rw [← ha]; ring,one_smul,
      zero_smul]
    exact (zero_add _).symm

/-- The entries of the rotation as linear functions of the turned pair. -/
theorem reading {Q : Type*} [Ring Q] [Algebra ℂ Q] (t : Turn Q) (A : Spin.Atlas S) {Y' : Matrix ω ω Q}
    (h : Y'*t.act A = 1) (k i : Fin 2) :
    ∑ x, ∑ y, p.dual k x y•(Y'*(Turn.constant (p.D i) : Matrix ω ω Q)*t.act A) x y = sharp t.r k i := by
  have h₁ : Turn.constant (p.D i)*t.act A = t.act A*(∑ j, sharp t.matrix j i•Spin.extend t.entries (p.D j)).map t.entries.val := by
    rw [Turn.act,← Turn.constant_val t (p.D i),← Matrix.map_mul,p.act_turned A t.matrix_det i,Matrix.map_mul]
  have h₂ (x y : ω) : (Y'*(Turn.constant (p.D i) : Matrix ω ω Q)*t.act A) x y = ∑ j, p.D j x y•sharp t.r j i := by
    rw [Matrix.mul_assoc,h₁,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.map_apply,Matrix.sum_apply,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₃ : t.entries.val (sharp t.matrix j i) = sharp t.r j i := by
      rw [sharp_apply,sharp_apply]
      fin_cases j <;> fin_cases i <;> simp [Turn.matrix]
    have h₄ : t.entries.val (Spin.extend t.entries (p.D j) x y) = algebraMap ℂ Q (p.D j x y) := t.entries.val.commutes _
    rw [Matrix.smul_apply,smul_eq_mul,map_mul,h₃,h₄,← Algebra.commutes,← Algebra.smul_def]
  simp only [h₂,Finset.smul_sum,smul_smul]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm,Finset.sum_comm]
  simp only [← Finset.sum_smul,p.pairing]
  simp

end Pointer

namespace Probe
variable {K : ℝ} {h : ℕ}

theorem Small.lie_norm {x : Probe K h} {c : ℝ} {E : Mat x.α} (hE : x.Small false c E) :
    normalizedHS ⁅E,x.F⁆ ≤ c*Real.sqrt x.δ*x.load := by
  let N := normalizedHS ⁅E,x.F⁆
  have hN : 0 ≤ N := normalizedHS_nonneg _
  have hs : normalizedHS (⁅E,x.F⁆)ᴴ = N := Kpz.Profile.Scatter.hs_adjoint _
  have ht : x.Test false (⁅E,x.F⁆)ᴴ N := by
    refine Test.of_drift hs.le ((Rotor.drift_trivial _ _).trans ?_)
    have h₁ : ‖flatten (x.G.at' 0)‖ ≤ 1 := by simpa using x.G.at_norm x.pos.le 0
    rw [hs]
    have := mul_le_mul_of_nonneg_right h₁ hN
    change 2*(‖flatten (x.G.at' 0)‖*N) ≤ 2*N
    linarith
  have h₁ := hE.pairing _ _ ht
  have h₂ : ‖ntr (⁅E,x.F⁆*(⁅E,x.F⁆)ᴴ)‖ = N^2 := by
    have h₃ : ntr (⁅E,x.F⁆*(⁅E,x.F⁆)ᴴ) = ((N^2:ℝ):ℂ) := by
      have := Kpz.Profile.Scatter.tau_square (⁅E,x.F⁆)ᴴ
      rw [conjTranspose_conjTranspose,hs] at this
      exact this
    rw [h₃,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg N)]
  rw [h₂] at h₁
  change N ≤ c*x.rate false*x.load
  have hc : 0 ≤ c*x.rate false*x.load := mul_nonneg (mul_nonneg hE.nonneg (x.rate_pos false).le) x.load_nonneg
  by_contra hh
  push Not at hh
  have := mul_lt_mul_of_pos_right hh (hc.trans_lt hh)
  nlinarith

end Probe

/-- The norm of one entry of an operator on the registers and the window. -/
theorem blocks_hs {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω] (M : PairM α ω) (x y : ω) :
    normalizedHS (blocks M x y) ≤ Real.sqrt (Fintype.card ω)*normalizedHS M := by
  have h₁ : hn (blkM M x y)^2 ≤ hn M^2 := by
    rw [hn_sq_blkM]
    exact (Finset.single_le_sum (f:=fun y => hn (blkM M x y)^2) (fun _ _ => sq_nonneg _) (mem_univ y)).trans
      (Finset.single_le_sum (f:=fun x => ∑ y, hn (blkM M x y)^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ x))
  have h₂ : hn (blkM M x y) ≤ hn M := le_of_sq_le_sq h₁ (hn_nonneg _)
  have hw : 0 < Real.sqrt (Fintype.card ω) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩)
  have h₃ : Real.sqrt (Fintype.card ω)*normalizedHS M = hn M/Real.sqrt (Fintype.card α) := by
    rw [normalizedHS,Fintype.card_prod,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  rw [h₃]
  exact div_le_div_of_nonneg_right h₂ (Real.sqrt_nonneg _)

theorem blocks_site {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω] (X : Mat ω) :
    blocks (siteHom α ω X) = Turn.constant X := by
  ext x y a b
  change ((1 : Mat α) ⊗ₖ X) (a,x) (b,y) = algebraMap ℂ (Mat α) (X x y) a b
  rw [kronecker_apply,Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,smul_eq_mul,mul_comm]

/-- The difference between a turned pair and the inverse rotation is negligible. -/
theorem reading_zero {A Q : Type*} [Ring A] [Algebra ℂ A] [Ring Q] [Algebra ℂ Q] (f : A →ₐ[ℂ] Q) (t : Turn Q)
    {ω : Type} [Fintype ω] [DecidableEq ω] {S : Triple (Mat ω)} (p : Pointer S) (B : Spin.Atlas S)
    {Y Y' : Matrix ω ω A} {G : Block A} (hG : G.map f = t.r) (hY : Y.map f = t.act B) (h : Y'*Y = 1) (k i : Fin 2) :
    f (∑ x, ∑ y, p.dual k x y•(Y'*(Turn.constant (p.D i) : Matrix ω ω A)*Y) x y-sharp G k i) = 0 := by
  have h₁ : Y'.map f*t.act B = 1 := by
    rw [← hY,← Matrix.map_mul,h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have h₂ : (Turn.constant (p.D i) : Matrix ω ω A).map f = Turn.constant (p.D i) := by
    ext x y
    exact f.commutes _
  have h₃ : (Y'*(Turn.constant (p.D i) : Matrix ω ω A)*Y).map f = Y'.map f*(Turn.constant (p.D i) : Matrix ω ω Q)*t.act B := by
    rw [Matrix.map_mul,Matrix.map_mul,h₂,hY]
  have h₄ : f (sharp G k i) = sharp t.r k i := by
    rw [← hG,sharp_apply,sharp_apply]
    fin_cases k <;> fin_cases i <;> simp
  rw [map_sub,h₄,← p.reading t B h₁ k i,map_sum,sub_eq_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul,← h₃]
  rfl

/-- The image of a reading under a homomorphism. -/
theorem reading_map {A Q ω : Type*} [Ring A] [Algebra ℂ A] [Ring Q] [Algebra ℂ Q] [Fintype ω] (f : A →ₐ[ℂ] Q)
    (d : Mat ω) (M : Matrix ω ω A) (g : A) :
    f (∑ x, ∑ y, d x y•M x y-g) = ∑ x, ∑ y, d x y•(M.map f) x y-f g := by
  rw [map_sub,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun y _ => map_smul f _ _

theorem constant_map {A Q : Type*} {ω : Type} [Ring A] [Algebra ℂ A] [Ring Q] [Algebra ℂ Q] (f : A →ₐ[ℂ] Q) (X : Mat ω) :
    (Turn.constant X : Matrix ω ω A).map f = Turn.constant X := by
  ext x y
  exact f.commutes _

theorem drift_sum {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (F : Mat α) (X : Block (Mat α)) :
    Rotor.drift F X ≤ ∑ i, ∑ j, normalizedHS ⁅X i j,F⁆ := by
  have he (i j : Fin 2) : ⁅X,Fundamental.scalar F⁆ i j = ⁅X i j,F⁆ := by
    rw [Ring.lie_def,Matrix.sub_apply,mul_scalar,scalar_mul,Ring.lie_def]
  have hn (i j) : 0 ≤ normalizedHS ⁅X i j,F⁆ := normalizedHS_nonneg _
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j)
  rw [Rotor.drift,Rotor.hs_flatten]
  simp only [he,Fin.sum_univ_two]
  have h₁ := hn 0 0
  have h₂ := hn 0 1
  have h₃ := hn 1 0
  have h₄ := hn 1 1
  nlinarith [mul_nonneg h₁ h₂,mul_nonneg h₁ h₃,mul_nonneg h₁ h₄,mul_nonneg h₂ h₃,mul_nonneg h₂ h₄,mul_nonneg h₃ h₄]

theorem blocks_lie {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω] (M : PairM α ω)
    (F : Mat α) (x y : ω) : blocks ⁅M,auxHom α ω F⁆ x y = ⁅blocks M x y,F⁆ := by
  have h : blocks (auxHom α ω F) = Matrix.diagonal fun _ => F := by
    ext x y a b
    change (F ⊗ₖ (1 : Mat ω)) (a,x) (b,y) = _
    rw [kronecker_apply,Matrix.one_apply,Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [Ring.lie_def,map_sub,map_mul,map_mul,h,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Ring.lie_def]

namespace StringAtlas
open Probe
variable {ω : Type} [Fintype ω] [DecidableEq ω] {S J : Triple (Mat ω)} {W : StringAtlas S J}
  {K : ℝ} {h : ℕ} {I : Type*} {P : I → Probe K h}

/-- An operator on the registers that almost commutes with a turned pair almost commutes with the rotor. -/
theorem observe (p : Pointer S) {C : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) {U : ∀ t, PairM (P t).α ω}
    (hU : ∀ t, W.Follows (P t).G C (C*((P t).δ*(P t).δ^h)) (U t))
    (uU : ∀ t, U t*(U t)ᴴ = 1 ∧ (U t)ᴴ*U t = 1) : ∃ c : ℝ, 0 ≤ c ∧ ∀ t,
      Rotor.drift (P t).F ((P t).G.at' 0) ≤ c*∑ i, normalizedHS ⁅(U t)ᴴ*siteHom (P t).α ω (p.D i)*U t,
        auxHom (P t).α ω (P t).F⁆+c*Real.sqrt (P t).δ*(P t).load := by
  obtain ⟨Y,hY,cY⟩ := window_class hC hK hU
  have hY : Represents Y U := hY
  obtain ⟨Y',hY',l,-⟩ := hY.inverse (fun t => (uU t).1) (fun t => (uU t).2)
  let Z (k i : Fin 2) : tame P := ∑ x, ∑ y, p.dual k x y•(Y'*(Turn.constant (p.D i) : Matrix ω ω (tame P))*Y) x y-
    sharp (field P hK 0) k i
  have hZ (k i) := small_of_reduce P false (E:=Z k i)
    (reading_zero (reduce P false) (turn P false hK) p W.atlas (G:=field P hK 0) rfl (cY false) l k i)
  choose c hc hs using hZ
  let e := (∑ k, ∑ x, ∑ y, ‖p.dual k x y‖)*Real.sqrt (Fintype.card ω)
  have he : 0 ≤ e := by positivity
  have hc' : 0 ≤ ∑ k, ∑ i, c k i := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => (hc k i).le
  refine ⟨e+∑ k, ∑ i, c k i,by positivity,fun t => ?_⟩
  let X (i : Fin 2) : PairM (P t).α ω := (U t)ᴴ*siteHom (P t).α ω (p.D i)*U t
  let N (i : Fin 2) := normalizedHS ⁅X i,auxHom (P t).α ω (P t).F⁆
  have hN (i) : 0 ≤ N i := normalizedHS_nonneg _
  have hz (k i) : (Z k i).1 t = ∑ x, ∑ y, p.dual k x y•blocks (X i) x y-sharp ((P t).G.at' 0) k i := by
    have h₁ : (Y'*(Turn.constant (p.D i) : Matrix ω ω (tame P))*Y).map (member P t) = blocks (X i) := by
      rw [map_mul,map_mul,blocks_site,← hY' t,← hY t,Matrix.map_mul,Matrix.map_mul,constant_map]
    have h₂ : member P t (sharp (field P hK 0) k i) = sharp ((P t).G.at' 0) k i := by
      rw [sharp_apply,sharp_apply]
      fin_cases k <;> fin_cases i <;> rfl
    refine (reading_map (member P t) (p.dual k) _ _).trans ?_
    rw [h₁,h₂]
  have hk (k i) : normalizedHS ⁅sharp ((P t).G.at' 0) k i,(P t).F⁆ ≤
      (∑ x, ∑ y, ‖p.dual k x y‖*Real.sqrt (Fintype.card ω))*N i+c k i*Real.sqrt (P t).δ*(P t).load := by
    have h₁ : sharp ((P t).G.at' 0) k i = ∑ x, ∑ y, p.dual k x y•blocks (X i) x y+(-1:ℂ)•(Z k i).1 t := by
      rw [hz]
      module
    rw [h₁,add_lie,smul_lie]
    refine (normalizedHS_add_le _ _).trans (add_le_add ?_ ?_)
    · have h₂ : ⁅∑ x, ∑ y, p.dual k x y•blocks (X i) x y,(P t).F⁆ =
          ∑ x, ∑ y, p.dual k x y•blocks ⁅X i,auxHom (P t).α ω (P t).F⁆ x y := by
        simp only [LieRing.of_associative_ring_bracket,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have := blocks_lie (X i) (P t).F x y
        rw [Ring.lie_def,Ring.lie_def] at this
        rw [this,smul_sub,smul_mul_assoc,mul_smul_comm]
      rw [h₂,Finset.sum_mul]
      refine (sum_hs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [Finset.sum_mul]
      refine (sum_hs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [hs_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (blocks_hs _ x y) (norm_nonneg _)
    · rw [hs_smul,norm_neg,norm_one,one_mul]
      exact (hs k i t).lie_norm
  rw [← Rotor.drift_sharp]
  refine (drift_sum _ _).trans ((Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hk k i).trans ?_)
  have hl := (P t).load_nonneg
  have hq := Real.sqrt_nonneg (P t).δ
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  have hS : 0 ≤ ∑ i, N i := Finset.sum_nonneg fun i _ => hN i
  have h₅ : 0 ≤ (∑ k, ∑ i, c k i)*∑ i, N i := mul_nonneg hc' hS
  have h₆ : 0 ≤ e*(Real.sqrt (P t).δ*(P t).load) := by positivity
  change e*∑ i, N i+(∑ k, ∑ i, c k i)*Real.sqrt (P t).δ*(P t).load ≤
    (e+∑ k, ∑ i, c k i)*∑ i, N i+(e+∑ k, ∑ i, c k i)*Real.sqrt (P t).δ*(P t).load
  nlinarith

end StringAtlas
end Kpz.Yangian.Corrected
