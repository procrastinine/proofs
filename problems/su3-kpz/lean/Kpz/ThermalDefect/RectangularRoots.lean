import Kpz.ThermalCurrent.VertexRayAutomatic
import Kpz.ThermalDefect.RectangularColour
import Kpz.ThermalRegister.PowerBasis
import Kpz.Yangian.UnitaryRoots

/-!
# Absorption for the exchange of two rectangles

A rectangular representation of SU(d) has a highest vector whose
weight is a multiple of a cominuscule weight. The estimate for graded
sites therefore applies when both the row and the physical site are
rectangles, at every real rapidity and with constants that do not
depend on the length of the row.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.LaxFamily Kpz.CurrentBound
open Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Sectors
open Kpz.ThermalState Kpz.ThermalState.Fusion Kpz.ThermalCurrent Kpz.ThermalCurrent.Reduction
open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir Kpz.Yangian.Unitary
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent.Extreme

namespace Kpz.ThermalDefect.Slots.Rectangular

/-- Every site with a rational square has the setting of its own bond. -/
def bondSetting {N p : ℕ} [NeZero p] {G : LieAlg N} {V : Rep G (Fin p)} (Q : RationalSquare V)
    (hV : 0 < V.cT) (hN : 0 < N) : Kpz.LaxFamily.Setting N p :=
  have hv : (Pi.single ⟨0,hN⟩ 1 : Fin N → ℝ) ≠ 0 := fun h => by
    simpa using congrFun h ⟨0,hN⟩
  have hz := V.act_ne_zero hV _ hv
  { 𝔤 := G
    V := V
    two_le := by
      by_contra hp
      have h₁ : p = 1 := by have := NeZero.ne p; omega
      subst h₁
      refine hz (Matrix.ext fun i j => ?_)
      have := V.trace_act (Pi.single ⟨0,hN⟩ 1)
      rw [Matrix.trace_fin_one] at this
      rw [Subsingleton.elim i 0,Subsingleton.elim j 0,this]
      rfl
    h := Q.h8
    h_herm := Q.herm
    h_inv := Q.invariant
    h_swap := by
      have h : swapM * Q.h8 = Q.h8 * swapM := by
        rw [RationalSquare.h8,TensorSquare.bond,Finset.mul_sum,Finset.sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm,smul_mul_assoc,Q.S.swap,Q.S.swap_right]
      rw [h,mul_assoc,swapM_mul_swapM,mul_one]
    h_ne := (Q.test _).nonscalar hz (V.trace_act _) two_ne_zero }

variable {n d k a s : ℕ} [NeZero d] [NeZero k] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) (R : RectangleModule (Fin k) d a s) (ha : a ≤ d)

omit [NeZero d] R hS in
lemma defining_positive : 0 < (unitScale S.V).cT :=
  mul_pos (by positivity) S.cV_pos

/-- Coordinates in the Lie algebra intertwine the two actions of a traceless matrix. -/
lemma send_action {M : One d} (hM : Matrix.trace M = 0) :
    send (unitScale S.V) (unitScale (R.aux S hS ha)) M = R.action M := by
  obtain ⟨z,rfl⟩ := traceless_mem hS hM
  rw [send_lc (defining_positive (S:=S)).ne',Rep.lc_apply,Rep.lc_apply,map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul]
  congr 1
  exact (map_smul R.action _ _).symm

/-- The root basis of a rectangular module. -/
def rowRoots : RootBasis (unitScale (R.aux S hS ha)) (Axis d) (Pair d) :=
  onRep (roots hS) (defining_positive (S:=S)).ne' _

lemma rowRoots_raise (p : Pair d) : (rowRoots hS R ha).E p = R.X p.val.2 p.val.1 := by
  refine (send_action hS R ha ?_).trans ?_
  · exact Matrix.trace_single_eq_of_ne _ _ _ p.property.ne
  exact (R.action_single _ _ _).trans (one_smul _ _)

lemma rowRoots_cartan (c : Axis d) :
    (rowRoots hS R ha).H c = ∑ i, (Unitary.axis c i : ℂ) • R.X i i := by
  refine (send_action hS R ha ?_).trans ?_
  · change Matrix.trace (diagonal _) = 0
    rw [trace_diagonal,← Complex.ofReal_sum,Unitary.axis_sum,Complex.ofReal_zero]
  change R.action (diagonal _) = _
  rw [← Matrix.sum_single_eq_diagonal,map_sum]
  exact sum_congr rfl fun i _ => R.action_single _ _ _

/-- The highest vector of a rectangle has a multiple of a cominuscule weight. -/
theorem highest_column : (rowRoots hS R ha).HighestColumn ((s:ℝ) • ray d a)
    (Matrix.replicateCol Unit R.ξ) where
  nonzero h := by
    have h₀ : R.ξ = 0 := funext fun i => congrFun (congrFun h i) ()
    have := R.unit
    rw [h₀,dotProduct_zero] at this
    exact zero_ne_one this
  raised p := by
    rw [rowRoots_raise,← Matrix.replicateCol_mulVec,R.toPrimitive.highest.kill _ _ p.property]
    rfl
  cartan c := by
    rw [rowRoots_cartan,← Matrix.replicateCol_mulVec,Matrix.sum_mulVec]
    ext i j
    simp only [Matrix.smul_mulVec,R.toPrimitive.highest.diag,Matrix.replicateCol_apply,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,ray,Unitary.coords,Scatter.level]
    rw [Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
    ring

lemma rows_match {k' a' s' : ℕ} [NeZero k'] (D : RectangleModule (Fin k') d a' s') (hb : a' ≤ d) :
    Matching (rowRoots hS R ha) (unitScale (D.aux S hS hb))
      (rowRoots hS D hb).H (rowRoots hS D hb).E :=
  ⟨fun c => ⟨hVec (roots hS) c,rfl,rfl⟩,fun j => ⟨eVec (roots hS) j,rfl,rfl⟩⟩

section
variable {b m p : ℕ} [NeZero p] (D : RectangleModule (Fin p) d b m) (hb : b ≤ d)
  (hD : 0 < (unitScale (D.aux S hS hb)).cT)

/-- The gaps of the exchange differ from the length of the row by a bounded amount. -/
theorem edge_gaps : EdgeGaps (S:=bondSetting (square D hS hb) hD (spin_count hS))
    (spectrum R D hS ha hb) s ((m+(d*m+(m+d)):ℕ):ℝ)
    (((m+1)^d:ℕ):ℝ) where
  edge j k hjk := by
    have h : ∀ {j k : Index R D} {i : Levi.Axis d a b},
        UnitStep ((chart R D hS ha hb).pos j) ((chart R D hS ha hb).pos k) i →
          |(|(spectrum R D hS ha hb).x j - (spectrum R D hS ha hb).x k| - (s:ℝ))| ≤
            ((m+(d*m+(m+d)):ℕ):ℝ) := by
      intro j k i hs
      have h₁ := (data R D hS ha hb).bounded j i
      have h₂ := peak R D hS ha hb i
      have h₃ := (data R D hS ha hb).dominant i
      have hn : (chart R D hS ha hb).pos k i + 1 ≤ min s m := by
        rw [← hs.1]
        exact h₁
      have h₄ : ((chart R D hS ha hb).pos k i:ℝ) + 1 ≤ s := by
        exact_mod_cast hn.trans (min_le_left _ _)
      have h₅ : ((chart R D hS ha hb).pos k i:ℝ) + 1 ≤ m := by
        exact_mod_cast hn.trans (min_le_right _ _)
      have h₆ : (0:ℝ) ≤ (chart R D hS ha hb).pos k i := Nat.cast_nonneg _
      rw [(data R D hS ha hb).value,(data R D hS ha hb).value,Coordinates.value_step hs,
        Coordinates.diff]
      change |(|(data R D hS ha hb).axis i (_+1) - (data R D hS ha hb).axis i _| - (s:ℝ))| ≤ _
      have h₇ : 0 ≤ (s:ℝ) + m + (data R D hS ha hb).ρ ⬝ᵥ (data R D hS ha hb).roots.γ i -
          2*((chart R D hS ha hb).pos k i:ℝ) - 1 := by linarith
      rw [Cominuscule.axis_diff,abs_neg,abs_of_nonneg h₇,abs_le]
      push_cast at h₂ ⊢
      have h₈ : (0:ℝ) ≤ d*m := by positivity
      have h₉ : (0:ℝ) ≤ d := Nat.cast_nonneg _
      constructor <;> linarith
    rcases (matches_chart R D hS ha hb).step hjk with ⟨i,hi | hi⟩
    · exact h hi
    rw [abs_sub_comm ((spectrum R D hS ha hb).x j)]
    exact h hi
  size := by
    have hi : Function.Injective fun j : Index R D => fun i : Levi.Axis d a b =>
        (⟨(data R D hS ha hb).m j i,Nat.lt_succ_of_le
          (((data R D hS ha hb).bounded j i).trans (min_le_right _ _))⟩ : Fin (m+1)) := by
      intro j k h
      apply (data R D hS ha hb).distinct
      rw [(data R D hS ha hb).coordinates,(data R D hS ha hb).coordinates]
      congr 2
      funext i
      exact congrArg Nat.cast (congrArg Fin.val (congrFun h i))
    have h := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fun,Fintype.card_fin] at h
    exact_mod_cast h.trans (Nat.pow_le_pow_right (Nat.succ_pos m) (axis_count d a b))

end

/-- **Registers of the rows on a rectangular site.** The steps of the dual sectors have the same
form for all lengths, the dimension is polynomial in the length, and the absorption time is the
square of the length up to a logarithm and a fixed power of the angle of the rapidity. -/
theorem row_absorption {b m p : ℕ} [NeZero p] (hS : IsDefiningSU S)
    (D : RectangleModule (Fin p) d b m) (hb : b ≤ d) (hD : 0 < (unitScale (D.aux S hS hb)).cT)
    {a : ℕ} (h₀ : 0 < a) (had : a < d) :
    ∃ (I : Type) (_ : Fintype I) (q : I → ℝ) (t T : ℝ) (l : ℕ), (∀ i, 0 < q i) ∧ 0 < t ∧
      (∀ᶠ s : ℕ in Filter.atTop, Fintype.card (RectangleBasis had.le s) ≤ (s+1)^l) ∧
      ∀ s : ℕ, 1 ≤ s → ∀ {k : ℕ} [NeZero k] (R : RectangleModule (Fin k) d a s),
        DualChart (unitScale (R.aux S hS had.le)) s 1 q ∧
        ∀ u : ℝ, T ≤ (s:ℝ)*angle s u^18 →
          ∀ Sec : LaxData.Sectors (unitScale (R.aux S hS had.le)).T,
            AbsorbsBoth (S:=bondSetting (square D hS hb) hD (spin_count hS))
              (A:=unitScale (R.aux S hS had.le)) Sec
              (spectralGate ((data R D hS had.le hb).phases (root R D)) u)
              (spectralGate ((data R D hS had.le hb).phases (root R D)) (-u))
              (t*(s:ℝ)^2*Real.log (2*s)/angle s u^18) := by
  have hN : 0 < n := spin_count hS
  let Q := bondSetting (square D hS hb) hD hN
  let U : RootBasis Q.V (Axis d) (Pair d) := rowRoots hS D hb
  let q₁ : Pair d := ⟨(⟨0,h₀.trans had⟩,⟨a,had⟩),h₀⟩
  have : Nonempty (Pair d) := ⟨q₁⟩
  have hm : Matching U (unitScale S.V) (roots hS).H (roots hS).E := onRep_matches _ _ _
  have hf : RootFrame U (half d) := hm.frame (frame hS) hD.ne'
  have hw : U.rootWeight = (roots hS).rootWeight := rfl
  have hfull : FullRank U.rootWeight := by rw [hw]; exact full hS
  have hg (j : Pair d) : ray d a ⬝ᵥ U.rootWeight j = 0 ∨ ray d a ⬝ᵥ U.rootWeight j = 1 := by
    rw [hw,roots_weight,ray_grade]
    split_ifs
    · exact Or.inr rfl
    exact Or.inl rfl
  have hl : ∃ j, ray d a ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2 := by
    refine ⟨q₁,?_,?_⟩
    · rw [hw,roots_weight,ray_grade,ite_eq_left ⟨h₀,le_rfl⟩]
    rw [hw,roots_weight,coords_direction]
    simp [Unitary.direction,q₁.property.ne,q₁.property.ne']
    norm_num
  obtain ⟨I,inst,Γ,⟨q⟩⟩ := Branching.cover hf hg hl false
  obtain ⟨I₀,inst₀,Γ₀,⟨q₀⟩⟩ := Branching.cover hf hg hl true
  obtain ⟨i,_⟩ := q.step hl.choose hl.choose_spec.1
  have : Nonempty I := ⟨i⟩
  have H := SiteBase.of_covers hf ⟨_,highest_column hS D hb⟩ hg q q₀
  have hx := direction_act U hD.ne' (ray d a)
  have r := grading_roots (S:=Q) hf hfull H.ray hg H.pairing (fun k => ⟨q.index k,q.root k⟩)
  have hj := adjointRep_isAdjoint Q
  let Z := (adjointRep Q).act (direction U (ray d a))
  have hz : Z*Z*Z=Z := by
    dsimp only [Z]
    rw [adjoint_act hj]
    exact grade_cubic hD.ne' hx hg
  obtain ⟨K,inst,μ,hl',hm',ho⟩ := Extreme.support hD.ne' hx hz hg
  obtain ⟨t,T,ht,h⟩ := edge_absorption Q _ r ((m+(d*m+(m+d)):ℕ):ℝ) (((m+1)^d:ℕ):ℝ)
    (by positivity) (by positivity) H.dual_positive hm' ho hj hz (direction_pair hf hfull hx hx)
  have hc {s k : ℕ} [NeZero k] (R : RectangleModule (Fin k) d a s) := rows_match hS R had.le D hb
  refine ⟨I₀,inst₀,DualRoots.origin Γ₀ (half d),t,T,2*Fintype.card (Pair d),
    DualRoots.positive H.dual_positive,ht,?_,fun s hs k _ R => ?_⟩
  · have (s : ℕ) : NeZero (Module.finrank ℂ (exteriorPower had.le s).hilbert) :=
      ⟨Fin.pos_iff_nonempty.mpr (Primitive.nonempty_index _) |>.ne'⟩
    have hd := PowerColumns.dimension (w:=U.rootWeight) (ω:=ray d a) (ρ:=half d)
      (A:=fun s => unitScale ((exteriorRectangle had.le s).aux S hS had.le)) BoundedGaps.identity (by
        filter_upwards [Filter.eventually_ge_atTop 1] with s hs
        exact H.columns (H.make_aux q q₀ hg hs (hc _) (highest_column hS _ had.le)) hs) H.ray
    filter_upwards [hd] with s hs
    rwa [Fintype.card_fin]
  have hX := highest_column hS R had.le
  have g := H.make_aux q q₀ hg hs (hc R) hX
  obtain ⟨Sec₀⟩ := H.register g hs
  obtain ⟨P⟩ := H.dual g hs Sec₀
  refine ⟨P.chart,fun u hT Sec => ?_⟩
  exact h s u hT ((data R D hS had.le hb).phases (root R D)) Sec (H.columns g hs).casimir
    ⟨highest_line (H.auxiliary g hs).positive.ne' ((hc R).act_linear hD.ne' hx) hX,
     levi_branch_of_table (H.auxiliary g hs) (H.same g hs) hfull
       ((hc R).act_linear hD.ne' hx) hg hj g.weights,
     H.adjoint_product g hs hj hl'⟩ (edge_gaps hS R had.le D hb hD) (H.dual g hs Sec)

end Kpz.ThermalDefect.Slots.Rectangular
