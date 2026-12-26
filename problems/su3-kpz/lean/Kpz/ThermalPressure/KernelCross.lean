import Kpz.ThermalPressure.KernelStrip
import Kpz.ThermalPressure.KernelEnd

/-!
# Exchanging two pairs of rows

Two pairs of rows, each at conjugate rapidities, are exchanged by a unitary
matrix on their four registers. The matrix is the one constructed for the
fundamental spin, and it exchanges the pairs over every rectangular spin.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalState.Fusion Kpz.ThermalDefect Kpz.ThermalDefect.Slots
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open Kpz.Profile.Scatter.RectangleModule
open Kpz.ThermalCurrent.Laurent (Swaps)
open scoped Kronecker

namespace Kpz.ThermalPressure.Kernel

open Braid hiding Mat

section Slots
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
  [Nonempty κ] [Fintype μ] [DecidableEq μ] {d : ℕ} [NeZero d]

lemma extend_comp (f : Mat ι →ₐ[ℂ] Mat κ) (g : Mat κ →ₐ[ℂ] Mat μ) (X : PairM ι (Fin d)) :
    extend (Fin d) g (extend (Fin d) f X) = extend (Fin d) (g.comp f) X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rfl

lemma first_extend (X : PairM ι (Fin d)) : gA κ X = extend (Fin d) (auxHom ι κ) X := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  rw [gA_apply,extend_entry,auxHom_apply,kronecker_apply,Matrix.one_apply]
  rfl

lemma second_extend (X : PairM κ (Fin d)) : gB ι X = extend (Fin d) (siteHom ι κ) X := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  rw [gB_apply,extend_entry,siteHom_apply,kronecker_apply,Matrix.one_apply]
  first | rfl | (rw [mul_comm]; rfl)

lemma extend_commute {f : Mat ι →ₐ[ℂ] Mat κ} {Q : Mat κ} (h : ∀ B, Commute Q (f B))
    (X : PairM ι (Fin d)) : Commute (auxHom κ (Fin d) Q) (extend (Fin d) f X) :=
  Intertwines.flatten_eq (A:=f.mapMatrix (flatten.symm X)) fun _ _ => (h _).eq

end Slots

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]

/-- The gate on one of four registers. -/
def slot₁ (X : PairM ι (Fin d)) := extend (Fin d) (front ι) (gA ι X)
def slot₂ (X : PairM ι (Fin d)) := extend (Fin d) (front ι) (gB ι X)
def slot₃ (X : PairM ι (Fin d)) := extend (Fin d) (back ι) (gA ι X)
def slot₄ (X : PairM ι (Fin d)) := extend (Fin d) (back ι) (gB ι X)

lemma slot₁_eq (X : PairM ι (Fin d)) : slot₁ X = extend (Fin d) (outside ι) (gA ι X) := by
  rw [slot₁,first_extend,extend_comp,extend_comp]
  exact congrArg (extend (Fin d) · X) (AlgHom.ext fun A => (first_slot A).symm)

lemma slot₂_eq (X : PairM ι (Fin d)) : slot₂ X = extend (Fin d) (middle ι) (gA ι X) := by
  rw [slot₂,first_extend,second_extend,extend_comp,extend_comp]
  exact congrArg (extend (Fin d) · X) (AlgHom.ext fun A => (second_slot A).symm)

lemma slot₃_eq (X : PairM ι (Fin d)) : slot₃ X = extend (Fin d) (middle ι) (gB ι X) := by
  rw [slot₃,first_extend,second_extend,extend_comp,extend_comp]
  exact congrArg (extend (Fin d) · X) (AlgHom.ext fun A => (third_slot A).symm)

lemma slot₄_eq (X : PairM ι (Fin d)) : slot₄ X = extend (Fin d) (outside ι) (gB ι X) := by
  rw [slot₄,second_extend,extend_comp,extend_comp]
  exact congrArg (extend (Fin d) · X) (AlgHom.ext fun A => (fourth_slot A).symm)

/-- An exchange of two registers that swaps the rapidities of the two gates. -/
def Hop (S : ℂ → Mat (ι × ι)) (U : ℂ → PairM ι (Fin d)) : Prop :=
  ∀ w ∈ strip, ∀ z ∈ strip, auxHom _ (Fin d) (S (w-z)) * (gA ι (U w) * gB ι (U z)) =
    gA ι (U z) * gB ι (U w) * auxHom _ (Fin d) (S (w-z))

variable {S : ℂ → Mat (ι × ι)} {U : ℂ → PairM ι (Fin d)}

/-- Four exchanges move one pair of gates past another. -/
lemma Hop.cross (h : Hop S U) {a b c e : ℂ} (ha : a ∈ strip) (hb : b ∈ strip) (hc : c ∈ strip)
    (he : e ∈ strip) :
    auxHom _ (Fin d) (middle ι (S (a-e)) * (front ι (S (a-c)) * (back ι (S (b-e)) * middle ι (S (b-c))))) *
      (slot₁ (U a) * slot₂ (U b) * (slot₃ (U c) * slot₄ (U e))) =
    (slot₁ (U c) * slot₂ (U e) * (slot₃ (U a) * slot₄ (U b))) *
      auxHom _ (Fin d) (middle ι (S (a-e)) * (front ι (S (a-c)) * (back ι (S (b-e)) *
        middle ι (S (b-c))))) := by
  have m₁ (Q : Mat (ι × ι)) (X : PairM ι (Fin d)) :
      Commute (auxHom _ (Fin d) (middle ι Q)) (slot₁ X) := by
    rw [slot₁_eq]; exact extend_commute (fun B => middle_outside Q B) _
  have m₄ (Q : Mat (ι × ι)) (X : PairM ι (Fin d)) :
      Commute (auxHom _ (Fin d) (middle ι Q)) (slot₄ X) := by
    rw [slot₄_eq]; exact extend_commute (fun B => middle_outside Q B) _
  have f₃ (Q : Mat (ι × ι)) (X : PairM (ι × ι) (Fin d)) :
      Commute (auxHom _ (Fin d) (front ι Q)) (extend (Fin d) (back ι) X) :=
    extend_commute (fun B => aux_site_comm Q B) _
  have b₁ (Q : Mat (ι × ι)) (X : PairM (ι × ι) (Fin d)) :
      Commute (auxHom _ (Fin d) (back ι Q)) (extend (Fin d) (front ι) X) :=
    extend_commute (fun B => (aux_site_comm B Q).symm) _
  have hm {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip) :
      auxHom _ (Fin d) (middle ι (S (w-z))) * (slot₂ (U w) * slot₃ (U z)) =
        slot₂ (U z) * slot₃ (U w) * auxHom _ (Fin d) (middle ι (S (w-z))) := by
    have := congrArg (extend (Fin d) (middle ι)) (h w hw z hz)
    simpa only [map_mul,extend_auxHom,← slot₂_eq,← slot₃_eq] using this
  have hf {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip) :
      auxHom _ (Fin d) (front ι (S (w-z))) * (slot₁ (U w) * slot₂ (U z)) =
        slot₁ (U z) * slot₂ (U w) * auxHom _ (Fin d) (front ι (S (w-z))) := by
    have := congrArg (extend (Fin d) (front ι)) (h w hw z hz)
    simpa only [map_mul,extend_auxHom,slot₁,slot₂,slot₃,slot₄] using this
  have hb' {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip) :
      auxHom _ (Fin d) (back ι (S (w-z))) * (slot₃ (U w) * slot₄ (U z)) =
        slot₃ (U z) * slot₄ (U w) * auxHom _ (Fin d) (back ι (S (w-z))) := by
    have := congrArg (extend (Fin d) (back ι)) (h w hw z hz)
    simpa only [map_mul,extend_auxHom,slot₁,slot₂,slot₃,slot₄] using this
  have mid {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip) (x y : ℂ) :
      auxHom _ (Fin d) (middle ι (S (w-z))) *
        (slot₁ (U x) * slot₂ (U w) * (slot₃ (U z) * slot₄ (U y))) =
      (slot₁ (U x) * slot₂ (U z) * (slot₃ (U w) * slot₄ (U y))) *
        auxHom _ (Fin d) (middle ι (S (w-z))) := by
    calc
      _ = slot₁ (U x) * (auxHom _ (Fin d) (middle ι (S (w-z))) * (slot₂ (U w) * slot₃ (U z))) *
          slot₄ (U y) := by
        simp only [← Matrix.mul_assoc,(m₁ _ _).eq]
      _ = _ := by
        rw [hm hw hz]
        simp only [Matrix.mul_assoc,(m₄ _ _).eq]
  have h₁ := mid hb hc a e
  have h₂ : SemiconjBy (auxHom _ (Fin d) (back ι (S (b-e))))
      (slot₁ (U a) * slot₂ (U c) * (slot₃ (U b) * slot₄ (U e)))
      (slot₁ (U a) * slot₂ (U c) * (slot₃ (U e) * slot₄ (U b))) :=
    SemiconjBy.mul_right ((b₁ _ _).mul_right (b₁ _ _)) (hb' hb he)
  have h₃ : SemiconjBy (auxHom _ (Fin d) (front ι (S (a-c))))
      (slot₁ (U a) * slot₂ (U c) * (slot₃ (U e) * slot₄ (U b)))
      (slot₁ (U c) * slot₂ (U a) * (slot₃ (U e) * slot₄ (U b))) :=
    SemiconjBy.mul_right (hf ha hc) ((f₃ _ _).mul_right (f₃ _ _))
  have h₄ := mid ha he c b
  simp only [map_mul]
  exact SemiconjBy.mul_left h₄ (SemiconjBy.mul_left h₃ (SemiconjBy.mul_left h₂ h₁))

/-- Restoring the order of the registers after the four exchanges. -/
lemma swap_slots (X Y : PairM (ι × ι) (Fin d)) :
    auxHom _ (Fin d) (swapM : Mat ((ι × ι) × (ι × ι))) *
      (extend (Fin d) (front ι) X * extend (Fin d) (back ι) Y) =
    extend (Fin d) (back ι) X * extend (Fin d) (front ι) Y *
      auxHom _ (Fin d) (swapM : Mat ((ι × ι) × (ι × ι))) := by
  have hf : Intertwines (swapM : Mat ((ι × ι) × (ι × ι))) ((front ι).mapMatrix (flatten.symm X))
      ((back ι).mapMatrix (flatten.symm X)) := fun i j => register_swap_left _
  have hb : Intertwines (swapM : Mat ((ι × ι) × (ι × ι))) ((back ι).mapMatrix (flatten.symm Y))
      ((front ι).mapMatrix (flatten.symm Y)) := fun i j => register_swap_right _
  exact SemiconjBy.mul_right hf.flatten_eq hb.flatten_eq

/-- The exchange of two pairs over an arbitrary physical spin. -/
theorem Hop.pairs (h : Hop S U) {a b c e : ℂ} (ha : a ∈ strip) (hb : b ∈ strip) (hc : c ∈ strip)
    (he : e ∈ strip) :
    Swaps (swapM * (middle ι (S (a-e)) * (front ι (S (a-c)) * (back ι (S (b-e)) * middle ι (S (b-c))))))
      (gA ι (U a) * gB ι (U b)) (gA ι (U c) * gB ι (U e)) := by
  have h₁ := h.cross ha hb hc he
  have h₂ := swap_slots (gA ι (U c) * gB ι (U e)) (gA ι (U a) * gB ι (U b))
  simp only [map_mul] at h₂
  change SemiconjBy _ (extend (Fin d) (front ι) _ * extend (Fin d) (back ι) _)
    (extend (Fin d) (back ι) _ * extend (Fin d) (front ι) _)
  change SemiconjBy (auxHom _ (Fin d) _) _ _
  simp only [map_mul] at h₁ ⊢
  exact SemiconjBy.mul_left h₂ h₁

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private lemma turned {M : Type*} [Monoid M] {a a' c c' x y w : M} (ay : Commute a y)
    (cy : Commute c y) (ax : Commute a' x) (cx : Commute c' x) (aa : Commute a a')
    (ac : Commute a c') (ca : Commute c a') (cc : Commute c c') (h₁ : c * a = 1)
    (h₂ : c' * a' = 1) (hw : w * (x * y) = y * x * w) :
    a * a' * w * (c * c') * (a * x * c * (a' * y * c')) =
      a' * y * c' * (a * x * c) * (a * a' * w * (c * c')) := by
  have hca : c * c' * (a * a') = 1 := by
    calc
      _ = c * (c' * a) * a' := by simp only [mul_assoc]
      _ = (c * a) * (c' * a') := by rw [← ac.eq]; simp only [mul_assoc]
      _ = 1 := by rw [h₁,h₂,one_mul]
  have h₃ : (a * x * c) * (a' * y * c') = a * a' * (x * y) * (c * c') := by
    calc
      _ = a * x * (c * a') * y * c' := by simp only [mul_assoc]
      _ = a * (x * a') * (c * y) * c' := by rw [ca.eq]; simp only [mul_assoc]
      _ = _ := by rw [← ax.eq,cy.eq]; simp only [mul_assoc]
  have h₄ : (a' * y * c') * (a * x * c) = a * a' * (y * x) * (c * c') := by
    calc
      _ = a' * y * (c' * a) * x * c := by simp only [mul_assoc]
      _ = a' * (y * a) * (c' * x) * c := by rw [← ac.eq]; simp only [mul_assoc]
      _ = (a' * a) * y * x * (c' * c) := by rw [← ay.eq,cx.eq]; simp only [mul_assoc]
      _ = _ := by rw [← aa.eq,← cc.eq]; simp only [mul_assoc]
  rw [h₃,h₄]
  calc
    _ = a * a' * w * (c * c' * (a * a')) * (x * y) * (c * c') := by simp only [mul_assoc]
    _ = a * a' * (w * (x * y)) * (c * c') := by rw [hca,mul_one]; simp only [mul_assoc]
    _ = a * a' * (y * x) * (c * c' * (a * a')) * w * (c * c') := by
      rw [hca,hw,mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- Changing the basis of the two pairs of registers. -/
lemma swaps_turn {W : Mat ((ι × ι) × (ι × ι))} {L D L' D' : Mat (ι × ι)}
    {X Y : PairM (ι × ι) (Fin d)} (h : Swaps W X Y) (hl : D * L = 1) (hl' : D' * L' = 1) :
    Swaps (front ι L * back ι L' * W * (front ι D * back ι D'))
      (auxHom _ (Fin d) L * X * auxHom _ (Fin d) D)
      (auxHom _ (Fin d) L' * Y * auxHom _ (Fin d) D') := by
  have hf (Q : Mat (ι × ι)) (Z : PairM (ι × ι) (Fin d)) :
      Commute (auxHom _ (Fin d) (front ι Q)) (extend (Fin d) (back ι) Z) :=
    extend_commute (fun B => aux_site_comm Q B) _
  have hb (Q : Mat (ι × ι)) (Z : PairM (ι × ι) (Fin d)) :
      Commute (auxHom _ (Fin d) (back ι Q)) (extend (Fin d) (front ι) Z) :=
    extend_commute (fun B => (aux_site_comm B Q).symm) _
  have hc (Q Q' : Mat (ι × ι)) : Commute (auxHom _ (Fin d) (front ι Q)) (auxHom _ (Fin d) (back ι Q')) :=
    Commute.map (aux_site_comm Q Q') (auxHom _ (Fin d))
  have h₁ : auxHom _ (Fin d) (front ι D) * auxHom _ (Fin d) (front ι L) = 1 := by
    rw [← map_mul,← map_mul,hl,map_one,map_one]
  have h₂ : auxHom _ (Fin d) (back ι D') * auxHom _ (Fin d) (back ι L') = 1 := by
    rw [← map_mul,← map_mul,hl',map_one,map_one]
  have he := turned (w:=auxHom _ (Fin d) W) (hf L Y) (hf D Y) (hb L' X) (hb D' X)
    (hc L L') (hc L D') (hc D L') (hc D D') h₁ h₂ h
  change auxHom _ (Fin d) _ * (extend (Fin d) (front ι) _ * extend (Fin d) (back ι) _) =
    extend (Fin d) (back ι) _ * extend (Fin d) (front ι) _ * auxHom _ (Fin d) _
  simp only [map_mul,extend_auxHom]
  exact he

end

section
variable {N : ℕ} {d : ℕ} [NeZero d] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : LaxFamily.Rep G ι}
  {J I J' I' : Type} [Fintype J] [Fintype I] [Fintype J'] [Fintype I']
  {P : PairSpectrum A V J} {C : Coordinates J I} {E : PairSpectrum A A J'} {D : Coordinates J' I'}

open scoped Matrix.Norms.L2Operator in
/-- The exchange of two registers, continued to the strip. -/
theorem channel_hop (h : C.Matches P) (hp : Phases C) (e : D.Matches E) (ep : Phases D) :
    Hop (fun z => swapM * spectralGate E D z) (spectralGate P C) := by
  let T (z : ℂ) := swapM * spectralGate E D z
  let l (w z : ℂ) := auxHom (ι × ι) (Fin d) (T (w-z)) *
    (gA ι (spectralGate P C w) * gB ι (spectralGate P C z))
  let r (w z : ℂ) := gA ι (spectralGate P C z) * gB ι (spectralGate P C w) *
    auxHom (ι × ι) (Fin d) (T (w-z))
  have hc : IsPreconnected strip := strip_convex.isPreconnected
  have h₀ : ((0:ℝ):ℂ) ∈ strip := Kpz.Profile.Cut.strip_real 0
  have hU : DifferentiableOn ℂ (spectralGate P C) strip := fun z hz =>
    (gate_differentiable P hp (le_of_lt hz)).differentiableWithinAt
  have hT : StripField (fun w z => T (w-z)) :=
    StripField.difference ((differentiableOn_const _).mul (exchange_differentiable E ep).1)
  have ha : DifferentiableOn ℂ (fun z => gA ι (spectralGate P C z)) strip :=
    (gA ι).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn hU
  have hb : DifferentiableOn ℂ (fun z => gB ι (spectralGate P C z)) strip :=
    (gB ι).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn hU
  have hd : ∀ z ∈ strip, DifferentiableOn ℂ (fun w => auxHom (ι × ι) (Fin d) (T (w-z))) strip :=
    fun z hz => (auxHom (ι × ι) (Fin d)).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn
      (hT.left z hz)
  have hd' : ∀ w ∈ strip, DifferentiableOn ℂ (fun z => auxHom (ι × ι) (Fin d) (T (w-z))) strip :=
    fun w hw => (auxHom (ι × ι) (Fin d)).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn
      (hT.right w hw)
  have hr (x y : ℝ) : l x y = r x y := (Channel.braid h hp e ep x y).symm
  have h₁ (y : ℝ) {w : ℂ} (hw : w ∈ strip) : l w y = r w y := by
    have hy := Kpz.Profile.Cut.strip_real y
    refine along_connected (f:=fun w => l w y) (g:=fun w => r w y) hc h₀
      (DifferentiableOn.analyticOnNhd ?_ strip_open) (DifferentiableOn.analyticOnNhd ?_ strip_open)
      (fun x => hr x y) hw
    · exact (hd _ hy).mul (ha.mul (differentiableOn_const _))
    · exact ((differentiableOn_const _).mul hb).mul (hd _ hy)
  intro w hw z hz
  refine along_connected (f:=fun z => l w z) (g:=fun z => r w z) hc h₀
    (DifferentiableOn.analyticOnNhd ?_ strip_open) (DifferentiableOn.analyticOnNhd ?_ strip_open)
    (fun y => h₁ y hw) hz
  · exact (hd' _ hw).mul ((differentiableOn_const _).mul hb)
  · exact (ha.mul (differentiableOn_const _)).mul (hd' _ hw)

end

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
  (R : RectangleModule ι d (i.1.val+1) (i.2+1))

lemma height_lt (i : RowIndex d) : i.1.val+1 < d := by have := i.1.isLt; omega

/-- The root that makes the pair of rows at `z`, `conj z` unitary. -/
def pairLeft (z : ℂ) : Mat (ι × ι) := R.pairRoot (Nat.succ_pos _) (height_lt i) (2*z.im)

/-- The unitary exchange of the pairs at `w` and at `z`. -/
def pairCross (w z : ℂ) : Mat ((ι × ι) × (ι × ι)) :=
  R.crossingUnitary (Nat.succ_pos _) (height_lt i) w.re z.re (2*w.im) (2*z.im)

/-- The spectral gate of a rectangular register, on its own index type. -/
def rowGateAt : ℂ → PairM ι (Fin p) :=
  spectralGate (spectrum R D hS (rank_bound i) (rank_bound site))
    (chart R D hS (rank_bound i) (rank_bound site))

lemma strip_hop : Hop (fun z => R.stripMatrix (Nat.succ_pos _) (height_lt i) (-Complex.I * z))
    (rowGateAt hS D R) := by
  intro w hw z hz
  have h := channel_hop (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site))
    (matches_chart R R hS (rank_bound i) (rank_bound i))
    (phases R R hS (rank_bound i) (rank_bound i)) w hw z hz
  have he := strip_eq hS R (Nat.succ_pos _) (height_lt i) (z:=w-z) (wide_sub hw hz)
  dsimp only at h ⊢
  have hq : swapM * (swapM * R.stripMatrix (Nat.succ_pos _) (height_lt i) (-Complex.I * (w-z))) =
      R.stripMatrix (Nat.succ_pos _) (height_lt i) (-Complex.I * (w-z)) := by
    rw [← Matrix.mul_assoc,swapM_mul_swapM,Matrix.one_mul]
  rw [he,hq] at h
  exact h

lemma conj_strip {z : ℂ} (hz : z ∈ strip) : (starRingEnd ℂ) z ∈ strip := by
  change |((starRingEnd ℂ) z).im| < 1/2
  rwa [Complex.conj_im,abs_neg]

lemma twice_lt {z : ℂ} (hz : z ∈ strip) : |2*z.im| < 1 := by
  have h : |z.im| < 1/2 := hz
  rw [abs_mul,abs_two]; linarith

/-- The exchange of two pairs of rows over every rectangular physical spin. -/
theorem pair_swaps {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip) {L L' : Mat (ι × ι)}
    (h : pairLeft R w * L = 1) (h' : pairLeft R z * L' = 1) :
    Swaps (pairCross R w z)
      (auxHom _ (Fin p) (pairLeft R w) * ordered (rowGateAt hS D R) (rowGateAt hS D R)
        w ((starRingEnd ℂ) w) * auxHom _ (Fin p) L)
      (auxHom _ (Fin p) (pairLeft R z) * ordered (rowGateAt hS D R) (rowGateAt hS D R)
        z ((starRingEnd ℂ) z) * auxHom _ (Fin p) L') := by
  have hl := mul_eq_one_comm.mp h
  have hl' := mul_eq_one_comm.mp h'
  have hs := swaps_turn ((strip_hop hS D R).pairs hw (conj_strip hw) hz (conj_strip hz)) hl hl'
  have hu (z : ℂ) : upper z.re (2*z.im) = -Complex.I * z ∧
      lower z.re (2*z.im) = -Complex.I * (starRingEnd ℂ) z := by
    have h₁ : z = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
    have h₂ : (starRingEnd ℂ) z = z.re - z.im * Complex.I := by apply Complex.ext <;> simp
    constructor
    · conv_rhs => rw [h₁]
      rw [upper]; push_cast; linear_combination (z.im:ℂ) * Complex.I_mul_I
    · rw [h₂,lower]; push_cast; linear_combination (-(z.im:ℂ)) * Complex.I_mul_I
  have hc : Ring.inverse (R.crossRoot (Nat.succ_pos _) (height_lt i) (2*w.im) (2*z.im)) =
      front ι L * back ι L' := by
    have hf : front ι (pairLeft R w) * front ι L = 1 := by rw [← map_mul,h,map_one]
    have hb : back ι (pairLeft R z) * back ι L' = 1 := by rw [← map_mul,h',map_one]
    have hr : R.crossRoot (Nat.succ_pos _) (height_lt i) (2*w.im) (2*z.im) * (front ι L * back ι L') = 1 := by
      change front ι (pairLeft R w) * back ι (pairLeft R z) * (front ι L * back ι L') = 1
      calc
        _ = front ι (pairLeft R w) * (back ι (pairLeft R z) * front ι L) * back ι L' := by
          simp only [Matrix.mul_assoc]
        _ = (front ι (pairLeft R w) * front ι L) * (back ι (pairLeft R z) * back ι L') := by
          rw [show back ι (pairLeft R z) * front ι L = front ι L * back ι (pairLeft R z) from
            (aux_site_comm _ _).symm]
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hf,hb,Matrix.one_mul]
    exact left_inv_eq_right_inv (Ring.inverse_mul_cancel _
      (IsUnit.of_mul_eq_one _ hr)) hr
  have he : pairCross R w z = front ι (pairLeft R w) * back ι (pairLeft R z) *
      (swapM * (middle ι (R.stripMatrix (Nat.succ_pos _) (height_lt i) (-Complex.I*(w-(starRingEnd ℂ) z))) *
        (front ι (R.stripMatrix (Nat.succ_pos _) (height_lt i) (-Complex.I*(w-z))) *
          (back ι (R.stripMatrix (Nat.succ_pos _) (height_lt i)
            (-Complex.I*((starRingEnd ℂ) w-(starRingEnd ℂ) z))) *
            middle ι (R.stripMatrix (Nat.succ_pos _) (height_lt i)
              (-Complex.I*((starRingEnd ℂ) w-z))))))) * (front ι L * back ι L') := by
    rw [pairCross,crossingUnitary,hc,crossing,(hu w).1,(hu w).2,(hu z).1,(hu z).2,Braid.cross]
    simp only [mul_sub]
    rfl
  rw [he]
  exact hs

end Kpz.ThermalPressure.Kernel
