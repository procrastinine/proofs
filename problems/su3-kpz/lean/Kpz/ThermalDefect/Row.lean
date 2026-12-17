import Kpz.ThermalDefect.Analytic
import Kpz.ThermalDefect.Product

/-!
# Products with different register dimensions

Every row specifies an ordinary finite matrix, including its scalar part.
A boundary row can have a nonzero scalar part before centring. We keep
it in the diagram, where it can affect the difference between the two
traces, even though its own centred partition ratio is one.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect


structure Row (d : ℕ) where
  Aux : Type
  [finite : Fintype Aux]
  [equal : DecidableEq Aux]
  [nonempty : Nonempty Aux]
  input : Term Aux d

attribute [instance] Row.finite Row.equal Row.nonempty

structure Curve (d : ℕ) where
  Aux : Type
  [finite : Fintype Aux]
  [equal : DecidableEq Aux]
  [nonempty : Nonempty Aux]
  A : ℂ → Term Aux d
  B : ℂ → Term Aux d

attribute [instance] Curve.finite Curve.equal Curve.nonempty

variable {d : ℕ} [NeZero d] {η θ : Bond d}

def Row.z (X : Row d) (η : Bond d) := limit η 1 (centred X.input)

def Curve.row (P : Curve d) (t : ℝ) (w : ℂ) : Row d where
  Aux := P.Aux
  input := P.A w + (t:ℂ) • P.B w

def centreMap (d : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    Term α d →L[ℂ] Term α d :=
  LinearMap.toContinuousLinearMap {
    toFun := centred
    map_add' := by
      intro X Y
      rw [centred,centred,centred,ntr_add,add_smul]
      abel
    map_smul' := by
      intro t X
      change centred (t • X) = t • centred X
      rw [centred,centred,ntr_smul,smul_sub,mul_smul] }

theorem Curve.analytic (P : Curve d) (η θ : Bond d)
    (t : ℝ) {w : ℂ} (ha : AnalyticAt ℂ P.A w) (hb : AnalyticAt ℂ P.B w) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g ((t:ℂ),w) ∧
      ∀ᶠ p : ℝ × ℂ in 𝓝 (t,w),
        g ((p.1:ℂ),p.2) = (P.row p.1 p.2).z (affineBond η θ p.1) := by
  let L := centreMap d P.Aux
  obtain ⟨g,hg,he⟩ := germ η θ (L ∘ P.A) (L ∘ P.B) t
    ((L.analyticAt _).comp ha) ((L.analyticAt _).comp hb)
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with p hp
  rw [hp,ratioLimit,Function.comp_apply,Function.comp_apply,← map_smul,← map_add]
  rfl

def Positive (z : ℂ) : Prop := ∃ x : ℝ, 0 < x ∧ z = (x : ℂ)

lemma Positive.ne {z : ℂ} (h : Positive z) : z ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := h
  exact_mod_cast hx.ne'

lemma Positive.mul {a b : ℂ} (h : Positive a) (k : Positive b) : Positive (a*b) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := k
  exact ⟨x*y,mul_pos hx hy,(Complex.ofReal_mul _ _).symm⟩

lemma Positive.add {a b : ℂ} (h : Positive a) (k : Positive b) : Positive (a+b) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := k
  exact ⟨x+y,add_pos hx hy,(Complex.ofReal_add _ _).symm⟩

variable {X Y Z : Row d}

lemma Row.pos (η : Bond d) (hx : X.inputᴴ = X.input) : Positive (X.z η) := by
  obtain ⟨ha,hb⟩ := centred_limit_pos η hx
  exact ⟨_,ha,Complex.ext rfl hb⟩

lemma Row.boundary (η : Bond d) (h : centred X.input = 0) : X.z η = 1 := by
  refine tendsto_nhds_unique (single_limit η 1 (centred X.input)) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  rw [single,value,h,map_zero,add_zero,div_self (partition_ne_zero _ 1 (free_herm _))]

omit [NeZero d] in
lemma BasisChange.mean_eq {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Term ι d} {B : Term κ d} (h : BasisChange A B) :
    ntr A = ntr B := by
  have D : Conjugacy A B := {
    i := h.i ⊗ₖ (1 : One d)
    j := h.j ⊗ₖ (1 : One d)
    left := by rw [← mul_kronecker_mul,h.left,Matrix.one_mul,one_kronecker_one]
    right := by rw [← mul_kronecker_mul,h.right,Matrix.one_mul,one_kronecker_one]
    action := h.action }
  rw [ntr,ntr,D.trace]
  simp only [Fintype.card_prod,Nat.cast_mul,h.card]

set_option maxHeartbeats 650000 in
/-- A product of two rows, up to a change of basis on the registers. -/
structure Joins (η : Bond d) (X Y Z : Row d) where
  R : Term Y.Aux d
  W : Term Y.Aux d
  passage : Passage η R Y.input W
  change : BasisChange (d:=d) (ι:=Z.Aux) (κ:=X.Aux × Y.Aux) Z.input (incoming X.input R Y.input)

lemma Joins.product (h : Joins η X Y Z) : Z.z η = X.z η * Y.z η := by
  unfold Row.z
  rw [← h.passage.centred_product,limit_centred,limit_centred,
    h.change.mean_eq,h.change.limit_eq]

/-- Products can include trivial boundary factors, in either order.
The order used by the train need not be a prescribed ordering of labels. -/
inductive Stack {J : Type} (η : Bond d) (P : J → Row d) : Finset J → Row d → Prop
  | boundary (X : Row d) (h : centred X.input = 0) : Stack η P ∅ X
  | leaf (j : J) : Stack η P {j} (P j)
  | phase {s : Finset J} {X Y : Row d}
      (same : BasisChange (centred X.input) (centred Y.input))
      (h : Stack η P s Y) : Stack η P s X
  | mul {s t : Finset J} {X Y Z : Row d} (h : Joins η X Y Z)
      (hx : Stack η P s X) (hy : Stack η P t Y) (hd : Disjoint s t) :
      Stack η P (s.disjUnion t hd) Z

theorem Stack.product {J : Type} {P : J → Row d} {s : Finset J} (h : Stack η P s X) :
    X.z η = ∏ j ∈ s, (P j).z η := by
  induction h with
  | boundary X h => rw [Row.boundary η h,prod_empty]
  | leaf j => rw [prod_singleton]
  | phase same _ ih => exact (same.limit_eq η).trans ih
  | mul h _ _ _ ih₁ ih₂ => rw [h.product,ih₁,ih₂,prod_disjUnion]

end Kpz.ThermalDefect
