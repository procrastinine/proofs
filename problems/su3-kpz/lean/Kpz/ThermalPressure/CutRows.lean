import Kpz.ThermalPressure.CutExchange
import Kpz.ThermalPressure.KernelEnd
import Kpz.ThermalPressure.CutCross
import Kpz.ThermalPressure.KernelFamily
import Kpz.ThermalCurrent.VertexLaurentBoundary
import Kpz.Profile.CoherentCost

/-!
# The cost of a list of rectangular rows in the thermal state

The rows of a finite list of rectangles act on the product of their exterior
registers. Over a rectangular site the distance between the vectors of two
disjoint lists is compared with the cost that the same two lists have in
the tracial state of the fundamental chain. The error is small when the
widths of the rectangles are large compared with the number of rows.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter Kpz.ThermalCurrent.Laurent
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Transport
variable {d : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A gate moves the local vectors by the operator `V`, and its register charge `Q` is
approximated at a cut by the vector `x`. -/
structure Transports [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β) (Z : Gate κ d) (Q : Mat κ)
    (V : G.form.H →L[ℂ] G.form.H) (x : G.form.H) : Prop where
  moves : Moves G Z V
  spin : Carried G (fullRegister Z Q) x

variable [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {Z : Gate κ d} {Q : Mat κ}
  {V : G.form.H →L[ℂ] G.form.H} {x : G.form.H}

/-- A physical cut of a gate that forgets its register transports the charge. -/
lemma transports_of_realizes [Nonempty κ] {q : One d} {C : G.PhysicalCut q} (hf : Fresh η β Z)
    (hp : 0 < G.susceptibility q) (h : Kpz.ThermalCurrent.Realizes Z Q C) :
    Transports G Z Q C.T C.transported :=
  ⟨moves_of_buffered hf.buffered h.action,
    ⟨finiteRegister Z Q,hf.register Q,GibbsLimit.PhysicalCut.limit_transported hp h⟩⟩

end Transport

section Registers
variable {α : Type} [Fintype α] [DecidableEq α]

/-- The matrices of one register, as matrices on the product of all registers. -/
def siteEmb (I : α → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (i : α) :
    Emb (I i) (∀ k, I k) :=
  { localFactor I i with map_star' := fun A => (localFactor_adjoint I i A).symm }

lemma siteEmb_commute (I : α → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] {i j : α}
    (h : i ≠ j) (A : Mat (I i)) (B : Mat (I j)) : Commute (siteEmb I i A) (siteEmb I j B) :=
  local_commute I h A B

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {a : α → ℕ} (ha : ∀ i, a i ≤ d) (s : α → RowLabel) (N : ℝ) {p : ℕ} [NeZero p] {q r : ℕ}
  (D : RectangleModule (Fin p) d q r) (hq : q ≤ d) (m : ℕ) {ι : Type} (π : ι → α)

/-- The gate of a list of rows, on cells of `m` sites. -/
abbrev rowsGate (L : List ι) : Gate (ExteriorRegister ha s N) (p^m) :=
  wordGate (fun i => siteEmb (ExteriorSite ha s N) (π i))
    (fun i => labelGate hS ha s N D hq m (π i)) L

lemma rowsGate_prod (L : List ι) : (rowsGate hS ha s N D hq m π L).R =
    ((L.map π).map fun i => Cut.extend (Fin (p^m)) (localFactor (ExteriorSite ha s N) i)
      (labelGate hS ha s N D hq m i).R).prod := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,← ih]
    rfl

omit [NeZero d] in
lemma rowsCharge_eq (q : Matrix (Fin d) (Fin d) ℂ) (L : List ι) :
    wordCharge (fun i => siteEmb (ExteriorSite ha s N) (π i))
      (fun i => (exteriorRectangle (ha (π i)) (width N (s (π i)))).action q) L =
        exteriorCharge ha s N q (L.map π) := by
  rw [wordCharge,exteriorCharge,List.map_map]
  rfl

/-- The interchange of the registers exchanges the two lists. -/
lemma rowsGate_exchange {L M : List ι} (hl : ((L ++ M).map π).Nodup)
    {W : Mat (ExteriorRegister ha s N)}
    (hW : W = blockUnitary (registerGates hS ha s N) (L.map π) (M.map π)) :
    auxHom (ExteriorRegister ha s N) (Fin (p^m)) W * (rowsGate hS ha s N D hq m π (L ++ M)).R =
      (rowsGate hS ha s N D hq m π (M ++ L)).R * auxHom (ExteriorRegister ha s N) (Fin (p^m)) W := by
  rw [List.map_append] at hl
  have h := blockUnitary_exchange (registerGates hS ha s N) (auxHom _ _) hl
    (registerGates_system hS ha s N D hq m)
  rw [← hW] at h
  rw [rowsGate_prod,rowsGate_prod,List.map_append,List.map_append,List.map_append,List.map_append,
    List.prod_append,List.prod_append]
  exact h

lemma traceCost_square {κ : Type} [Fintype κ] [DecidableEq κ] (W A H : Mat κ) :
    traceCost W A H = ((ntr (A*A)).re + (ntr (H*H)).re - 2*(ntr (Wᴴ*A*W*H)).re)/2 := rfl

end Registers

section Cost
variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {site : RowIndex d} (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {m : ℕ} [NeZero m] {c : Flows}

/-- The charge of a register, as the action of a matrix. -/
lemma register_charge {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {a s : ℕ}
    (R : RectangleModule ι d a s) (ha : a ≤ d) (v : Fin n → ℝ) :
    (unitScale (R.aux S hS ha)).act v = R.action (S.V.act (Real.sqrt 2 • v)) := by
  rw [register_act,LaxFamily.Rep.act_smul,map_smul]

/-- **Thermal and tracial costs of two lists of rows.** The constants depend on the interaction,
the site, the size of the cells and the charge, but not on the rows. -/
theorem rows_cost (hc : Periodic.width c + 1 ≤ m) (v : Fin n → ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (G : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1)
        {α : Type} [Fintype α] [DecidableEq α] {ι : Type} {a : α → ℕ} (ha : ∀ i, a i ≤ d)
        (s : α → RowLabel) {N : ℝ} {π : ι → α}
        (_ : Function.Injective π) {L M : List ι} (_ : (L ++ M).Nodup)
        {V : ι → G.form.H →L[ℂ] G.form.H} {x : ι → G.form.H} {U₀ U₁ : ℝ},
        1 ≤ U₀ → (∀ i, U₀ ≤ width N (s (π i))) → (∀ i, (width N (s (π i)) : ℝ) ≤ U₁) →
        (∀ i, Transports G (labelGate hS ha s N D (rank_bound site) m (π i))
          ((exteriorRectangle (ha (π i)) (width N (s (π i)))).action
            (S.V.act (Real.sqrt 2 • v))) (V i) (x i)) →
        C * (L ++ M).length ≤ U₀ → ∀ {j : ℕ}, 1 ≤ j →
        |‖wordSpin V x L - wordSpin V x M‖^2 / 2 -
          traceCost (blockUnitary (registerGates hS ha s N) (L.map π) (M.map π))
            (exteriorCharge ha s N (S.V.act (Real.sqrt 2 • v)) (L.map π))
            (exteriorCharge ha s N (S.V.act (Real.sqrt 2 • v)) (M.map π))| ≤
          C * ((1/2)^j + (L ++ M).length / U₀) * ((L ++ M).length * U₁)^2 +
            C * (K*j+2) * ((L ++ M).length * U₁) := by
  obtain ⟨K,hK,C,hC,h⟩ := cross_cost ((square D hS (rank_bound site)).cellEnergy hc) 1
  obtain ⟨B,hB,ht⟩ := wide_train hS D hc
  obtain ⟨y,hy⟩ : ∃ y : Fin n → ℝ, y = Real.sqrt 2 • v := ⟨_,rfl⟩
  rw [← hy]
  obtain ⟨Λ,hΛ⟩ : ∃ Λ : ℝ, Λ = Scatter.spinFactor d * ‖S.V.act y‖ := ⟨_,rfl⟩
  have hΛ₀ : 0 ≤ Λ := by rw [hΛ]; unfold Scatter.spinFactor; positivity
  obtain ⟨P,hP⟩ : ∃ P : ℝ, P = ‖cellSpin ((spin hS D).act v) m‖ := ⟨_,rfl⟩
  have hP₀ : 0 ≤ P := by rw [hP]; exact norm_nonneg _
  refine ⟨K,hK,B + C*(1+B)*Λ^2 + 6*(P*Λ),by positivity,?_⟩
  intro G α _ _ ι a ha s N π hπ L M hl V x U₀ U₁ hU₀ hw₀ hw₁ hT hlen j hj
  have hz : 0 < U₀ := by linarith
  have hw (i : ι) : 1 ≤ width N (s (π i)) := by exact_mod_cast hU₀.trans (hw₀ i)
  have hU₁ : 0 ≤ (L ++ M).length * U₁ := by
    rcases (L ++ M).eq_nil_or_concat with h₀ | ⟨_,i,_⟩
    · rw [h₀]; simp
    · exact mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hw₁ i))
  choose T hTf hTb using fun i : ι => ht (exteriorRectangle (ha (π i)) (width N (s (π i))))
    (ha (π i)) (hw i) (N * (s (π i)).v)
  have hf : ∀ i j : ι, i ≠ j → ∀ A B', Commute (siteEmb (ExteriorSite ha s N) (π i) A)
      (siteEmb (ExteriorSite ha s N) (π j) B') := fun i j hij A B' =>
    siteEmb_commute _ (fun e => hij (hπ e)) A B'
  have hsum (g : ι → ℝ) (b : ℝ) (hg : ∀ i, g i ≤ b) (A : List ι) :
      (A.map g).sum ≤ A.length * b := by
    induction A with
    | nil => simp
    | cons i A ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      push_cast
      linarith [hg i]
  have hBs : ((L ++ M).map fun i => (T i).B).sum ≤ B * ((L ++ M).length / U₀) := by
    refine (hsum _ (B/U₀) (fun i => (hTb i).trans ?_) _).trans_eq (by ring)
    exact div_le_div_of_nonneg_left hB.le hz (hw₀ i)
  have hB₁ : B * ((L ++ M).length / U₀) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one hz]
    refine le_trans ?_ hlen
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h₁ : 0 ≤ C*(1+B)*Λ^2 := by positivity
    have h₂ : 0 ≤ 6*(P*Λ) := by positivity
    linarith
  have hF : ((L ++ M).map fun i => ‖(exteriorRectangle (ha (π i))
      (width N (s (π i)))).action (S.V.act y)‖).sum ≤ Λ * ((L ++ M).length * U₁) := by
    refine (hsum _ (Λ*U₁) (fun i => ?_) _).trans_eq (by ring)
    refine (action_norm _ (ha (π i)) (hw i) _).trans ?_
    calc _ = Λ * (width N (s (π i))) := by rw [hΛ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw₁ i) hΛ₀
  have hnd : ((L ++ M).map π).Nodup := hl.map hπ
  have hx := h G (f := fun i => siteEmb (ExteriorSite ha s N) (π i))
    (g := fun i => labelGate hS ha s N D (rank_bound site) m (π i))
    (Q := fun i => (exteriorRectangle (ha (π i)) (width N (s (π i)))).action (S.V.act y))
    (p := cellSpin ((spin hS D).act v) m)
    (blockUnitary_star (registerGates hS ha s N) (L.map π) (M.map π)) hf T hTf
    (fun i => (hT i).moves) (fun i => (hT i).spin) hl
    (rowsGate_exchange hS ha s N D (rank_bound site) m π hnd rfl)
    (fun i => RectangleModule.action_herm _ (S.V.act_herm y))
    (fun i => ntr_eq_zero_of_trace _ (RectangleModule.trace_action_zero _ (ha (π i))
      (S.V.trace_act y)))
    (fun i => by
      have h₁ := rotate_group (ThermalVertex.rotates_act (Channel.gateAt (matches_chart (exteriorRectangle (ha (π i))
        (width N (s (π i)))) D hS (ha (π i)) (rank_bound site)) (N * (s (π i)).v)).total v) m
      rw [register_charge,← hy] at h₁
      exact h₁)
    hBs hB₁ hF hj
  have hE := crossCharge_square (f := fun i => siteEmb (ExteriorSite ha s N) (π i))
    (Q := fun i => (exteriorRectangle (ha (π i)) (width N (s (π i)))).action (S.V.act y))
    (L := L) (M := M) (blockUnitary_star (registerGates hS ha s N) (L.map π) (M.map π))
  rw [hE,rowsCharge_eq,rowsCharge_eq,← hP] at hx
  rw [traceCost_square]
  have h₁ : ∀ A B' D : ℝ, |A - B'| ≤ D → |A/2 - B'/2| ≤ D/2 := fun A B' D h => by
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  refine (h₁ _ _ _ hx).trans ?_
  obtain ⟨X,hX⟩ : ∃ X : ℝ, X = (L ++ M).length * U₁ := ⟨_,rfl⟩
  obtain ⟨u,hu⟩ : ∃ u : ℝ, u = (L ++ M).length / U₀ := ⟨_,rfl⟩
  have hu₀ : 0 ≤ u := by rw [hu]; positivity
  have hp : (0:ℝ) ≤ (1/2)^j := by positivity
  rw [← hX] at hU₁ ⊢
  rw [← hu]
  have h₂ : (1/2:ℝ)^j + B*u ≤ (1+B)*((1/2)^j + u) := by nlinarith [mul_nonneg hB.le hp]
  have h₃ : C*(((1/2:ℝ)^j + B*u)*(Λ*X)^2) ≤ C*((1+B)*((1/2)^j + u)*(Λ*X)^2) := by gcongr
  have h₄ : (0:ℝ) ≤ K*j+2 := by positivity
  calc _ = C*(((1/2:ℝ)^j + B*u)*(Λ*X)^2) + 6*(P*Λ)*(K*j+2)*X := by ring
    _ ≤ C*((1+B)*((1/2)^j + u)*(Λ*X)^2) + 6*(P*Λ)*(K*j+2)*X := by linarith
    _ = (C*(1+B)*Λ^2)*((1/2)^j + u)*X^2 + 6*(P*Λ)*(K*j+2)*X := by ring
    _ ≤ (B + C*(1+B)*Λ^2 + 6*(P*Λ))*((1/2)^j + u)*X^2 +
        (B + C*(1+B)*Λ^2 + 6*(P*Λ))*(K*j+2)*X := by
      have h₅ : 0 ≤ C*(1+B)*Λ^2 := by positivity
      have h₆ : 0 ≤ 6*(P*Λ) := by positivity
      gcongr <;> linarith

end Cost
end Kpz.ThermalPressure.Kernel
