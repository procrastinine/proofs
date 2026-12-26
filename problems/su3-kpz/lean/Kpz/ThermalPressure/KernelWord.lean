import Kpz.ThermalPressure.KernelRowStrand

/-!
# Words of rows

A list of rows, each at its own rapidity path, is a strand. The rows of a
word can be exchanged with another strand one at a time, so the exchange
of two words is bounded by the product over the pairs. When the rapidity
of a row does not move, its gate is unitary and only its end term counts.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.Profile
open Kpz.ThermalCurrent.Laurent (Swaps)
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

namespace Strand
variable {k : ℕ} [NeZero k] {η : Bond k} {g : GibbsLimit η 1}

/-- The gate that leaves the register alone. -/
def freeGate (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) : Gate α k where
  R := 1
  unit_left := by rw [conjTranspose_one,Matrix.one_mul]
  unit_right := by rw [conjTranspose_one,Matrix.one_mul]

lemma one_size {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] : ‖(1 : Mat ι)‖ ≤ 1 :=
  CStarRing.norm_one.le

section Free
variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

omit [NeZero k] in
lemma swaps_free (Z : Term γ k) : Swaps (1 : Mat (α × γ)) (1 : Term α k) Z := by
  change auxHom _ _ 1 * (Mixed.left _ _ _ 1 * _) = _ * Mixed.left _ _ _ 1 * auxHom _ _ 1
  simp only [map_one,Matrix.one_mul,Matrix.mul_one]

omit [NeZero k] in
lemma free_swaps (Z : Term α k) : Swaps (1 : Mat (α × γ)) Z (1 : Term γ k) := by
  change auxHom _ _ 1 * (_ * Mixed.right _ _ _ 1) = Mixed.right _ _ _ 1 * _ * auxHom _ _ 1
  simp only [map_one,Matrix.one_mul,Matrix.mul_one]

end Free

variable (g) in
/-- No rows at all. -/
def idle : Strand g where
  Aux := Unit
  field := .constant 1 1 0
  gate _ _ := freeGate Unit k
  input _ _ := 0
  real u v := {
    gate := rfl
    inverse := conjTranspose_one.symm
    through := by
      refine ⟨isUnit_one,fun n => ?_⟩
      have h₁ : sweep (1 : Term Unit k) (n+1) = 1 :=
        List.prod_eq_one fun x hx => by
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
          exact map_one _
      have h₂ : exitTerm (1 : Term Unit k) 0 = 0 := by simp [exitTerm]
      change SemiconjBy (sweep (1 : Term Unit k) (n+1)) (inserted η 0 n)
        (outgoing η (exitTerm 1 0) n)
      rw [h₁,h₂,inserted,ThermalDefect.outgoing,map_zero,map_zero]
      exact SemiconjBy.one_left _
    herm := conjTranspose_zero
    out := by simp [CutField.constant,exitTerm] }
  op _ _ := ContinuousLinearMap.id ℂ _
  moves u v a := by
    refine ⟨fun _ => a,fun ε hε => ?_,tendsto_const_nhds⟩
    have hu (n : ℕ) : (freeGate Unit k).Ug (r:=n) = 1 := List.prod_eq_one fun x hx => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact map_one _
    refine Eventually.of_forall fun _ => Eventually.of_forall fun n => ?_
    rw [fullSweep,hu,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,sub_self,Matrix.mul_zero,
      gibbs,Matrix.mul_zero,Matrix.trace_zero,zero_div,Complex.zero_re]
    exact hε.le

lemma idle_mass (u v : ℝ) : (idle g).mass u v = 1 := by
  refine tendsto_nhds_unique (single_limit η 1 (0 : Term Unit k)) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  rw [ThermalDefect.single,map_zero,value,add_zero]
  exact (div_self (partition_ne_zero _ _ (free_herm η))).symm

lemma idle_sized : (idle g).Sized 1 0 where
  large := le_rfl
  gate _ _ _ _ := one_size
  inverse _ _ _ _ := one_size
  out _ _ _ _ := norm_zero.le

variable {A B C : Strand g}

/-- Nothing has to be exchanged with an empty strand. -/
def idle_left (B : Strand g) : Crossing (idle g) B 1 where
  E _ _ := 1
  D _ _ := 1
  exchange := .const _
  inverse := .const _
  star _ _ := conjTranspose_one.symm
  unit _ _ := by rw [conjTranspose_one,Matrix.one_mul]
  swaps u v := swaps_free (α:=Unit) (B.gate u v).R
  large := le_rfl
  bound _ _ _ _ := ⟨one_size,one_size⟩

def idle_right (A : Strand g) : Crossing A (idle g) 1 where
  E _ _ := 1
  D _ _ := 1
  exchange := .const _
  inverse := .const _
  star _ _ := conjTranspose_one.symm
  unit _ _ := by rw [conjTranspose_one,Matrix.one_mul]
  swaps u v := free_swaps (γ:=Unit) (A.gate u v).R
  large := le_rfl
  bound _ _ _ _ := ⟨one_size,one_size⟩

/-- A word of strands. -/
def word : List (Strand g) → Strand g
  | [] => idle g
  | A :: l => A.join (word l)

lemma word_op (l : List (Strand g)) (u v : ℝ) :
    (word l).op u v = (l.map (fun A => A.op u v)).reverse.prod := by
  induction l with
  | nil => rfl
  | cons A l ih =>
    change (word l).op u v ∘L A.op u v = _
    rw [ih,List.map_cons,List.reverse_cons,List.prod_append,List.prod_singleton]
    rfl

lemma word_mass (l : List (Strand g)) (u v : ℝ) :
    (word l).mass u v = (l.map (fun A => A.mass u v)).prod := by
  induction l with
  | nil => exact idle_mass u v
  | cons A l ih => rw [word,join_mass,ih,List.map_cons,List.prod_cons]

lemma word_sized {b : ℝ} (l : List (Strand g)) (h : ∀ A ∈ l, A.Sized 1 b) :
    (word l).Sized 1 (l.length*b) := by
  induction l with
  | nil => simpa [word] using idle_sized
  | cons A l ih =>
    have := (h A (by simp)).join (ih fun B hB => h B (by simp [hB]))
    rw [one_mul,one_mul,mul_one] at this
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact this

lemma word_left {κ : ℝ} (l : List (Strand g)) (h : ∀ A ∈ l, Nonempty (Crossing A C κ)) :
    Nonempty (Crossing (word l) C (κ^l.length)) := by
  induction l with
  | nil => exact ⟨by simpa [word] using idle_left C⟩
  | cons A l ih =>
    obtain ⟨X⟩ := h A (by simp)
    obtain ⟨Y⟩ := ih fun B hB => h B (by simp [hB])
    rw [List.length_cons,pow_succ']
    exact ⟨X.prepend Y⟩

lemma word_right {κ : ℝ} (l : List (Strand g)) (h : ∀ B ∈ l, Nonempty (Crossing A B κ)) :
    Nonempty (Crossing A (word l) (κ^l.length)) := by
  induction l with
  | nil => exact ⟨by simpa [word] using idle_right A⟩
  | cons B l ih =>
    obtain ⟨X⟩ := h B (by simp)
    obtain ⟨Y⟩ := ih fun C hC => h C (by simp [hC])
    rw [List.length_cons,pow_succ']
    exact ⟨X.append Y⟩

end Strand

section Cost
variable {k : ℕ} [NeZero k]

lemma word_cost (η : Bond k) (b₀ b₁ ρ : ℝ) (d : ℕ) (hb : 0 ≤ b₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n n' i r : ℕ) (M : ℝ), 0 ≤ M →
      Strand.overlapCost η (1*((17^((i+1)*d))^n*(17^((i+1)*d))^n)) (1*ρ)
        (n*b₀ + 1*(n'*b₀+b₁)*1) r M ≤
          Real.exp (C * ((1+n+n')*(i+1))) * ((ρ^(r+1))^8*M) := by
  let h := ‖η.h‖
  let q := 4 * |(-1:ℝ)| * h
  let E := 2 * Real.exp (2*(|(-1:ℝ)| * (2*h + (b₁ + ρ*h*ρ + h))) + 2*q*Real.exp q)
  have hE : 0 ≤ E := by positivity
  have hl : 0 ≤ Real.log 17 := Real.log_nonneg (by norm_num)
  refine ⟨E + 2*b₀ + 4*d*Real.log 17,by positivity,fun n n' i r M hM => ?_⟩
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn' : (0:ℝ) ≤ n' := Nat.cast_nonneg _
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hR : 0 ≤ (ρ^(r+1))^8*M := mul_nonneg (by positivity) hM
  have h₁ : Strand.overlapCost η (1*((17^((i+1)*d))^n*(17^((i+1)*d))^n)) (1*ρ)
      (n*b₀ + 1*(n'*b₀+b₁)*1) r M = E * Real.exp (2*b₀*(n+n')) *
        Real.exp (4*d*Real.log 17*((i+1)*n)) * ((ρ^(r+1))^8*M) := by
    have hp : ((17:ℝ)^((i+1)*d))^n = Real.exp (Real.log 17 * ((i+1)*d*n)) := by
      rw [← pow_mul]
      calc
        _ = Real.exp (Real.log 17)^((i+1)*d*n) := by rw [Real.exp_log (by norm_num)]
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hs : 2*(|(-1:ℝ)| * (2*h + (n*b₀ + 1*(n'*b₀+b₁)*1 + 1*ρ*h*(1*ρ) + h))) + 2*q*Real.exp q =
        (2*(|(-1:ℝ)| * (2*h + (b₁ + ρ*h*ρ + h))) + 2*q*Real.exp q) + 2*b₀*(n+n') := by
      rw [abs_neg,abs_one]; ring
    rw [Strand.overlapCost,centrePrice]
    change 2 * Real.exp (2*(|(-1:ℝ)| * (2*h + (n*b₀ + 1*(n'*b₀+b₁)*1 + 1*ρ*h*(1*ρ) + h))) +
      2*q*Real.exp q) * _ = _
    have he : Real.exp (4*d*Real.log 17*((i+1)*n)) =
        (Real.exp (Real.log 17*((i+1)*d*n)) * Real.exp (Real.log 17*((i+1)*d*n)))^2 := by
      rw [← Real.exp_add,← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hs,hp,Real.exp_add _ (2*b₀*(n+n')),one_mul,one_mul,he]
    simp only [E]
    ring
  have ht : (1:ℝ) ≤ (1+n+n')*(i+1) := by nlinarith [mul_nonneg hn hi,mul_nonneg hn' hi]
  have h₂ : E ≤ Real.exp (E*((1+n+n')*(i+1))) :=
    (le_mul_of_one_le_right hE ht).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  rw [h₁]
  refine mul_le_mul_of_nonneg_right ?_ hR
  calc
    _ ≤ Real.exp (E*((1+n+n')*(i+1))) * Real.exp (2*b₀*((1+n+n')*(i+1))) *
        Real.exp (4*d*Real.log 17*((1+n+n')*(i+1))) := by
      have h₃ : (n:ℝ)+n' ≤ (1+n+n')*(i+1) := by nlinarith [mul_nonneg hn hi,mul_nonneg hn' hi]
      have h₄ : ((i:ℝ)+1)*n ≤ (1+n+n')*(i+1) := by nlinarith [mul_nonneg hn hi,mul_nonneg hn' hi]
      gcongr
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

end Cost

section Rectangles
open Kpz.ThermalDefect.Slots Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

/-- The bound on the gates of all rows over one rectangular spin. -/
def gateCost (site : RowIndex d) : ℝ := 17^((site.2+1)*d)

lemma row_extended (R : RectangleModule (ι i) d (i.1.val+1) (i.2+1)) :
    Extended (rectangleRow hS D R).U (gateCost site) :=
  spectral_extended (phases R D hS (rank_bound i) (rank_bound site))
    (fun j k => ((data R D hS (rank_bound i) (rank_bound site)).bounded j k).trans
      (min_le_right _ _)) (axis_count d _ _)

namespace Rows
variable (X : Rows hS D R hc g v)

lemma moves (i : RowIndex d) (u : ℝ) :
    Moves g (cellGate (rowGate (rectangleRow hS D (R i)) u) m) (X.cut i u).T :=
  moves_of_buffered (Channel.gate_fresh (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (spin_count hS) (register_positive hS (R i)) (spin_positive hS D) u m _ 1).buffered
    (X.realizes i u).action

/-- One row whose rapidity follows a path. -/
def line (i : RowIndex d) (p : Path) : Strand g :=
  rowStrand (rectangleRow hS D (R i)) (row_extended (R i)) (fun u => (X.cut i u).T) (X.moves i) p

lemma line_crossing (i j : RowIndex d) {p q : Path} {t : ℕ} (ht : min (i.2+1) (j.2+1) ≤ t)
    (hpq : ∀ w ∈ strip, ∀ z ∈ strip, |(p.r w z - q.r w z).im| ≤ 7/8) :
    Nonempty (Strand.Crossing (X.line i p) (X.line j q) (17^(t*d))) :=
  ⟨rowCrossing (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (phases (R i) D hS (rank_bound i) (rank_bound site))
    (matches_chart (R j) D hS (rank_bound j) (rank_bound site))
    (phases (R j) D hS (rank_bound j) (rank_bound site))
    (matches_chart (R i) (R j) hS (rank_bound i) (rank_bound j))
    (phases (R i) (R j) hS (rank_bound i) (rank_bound j))
    (fun k l => ((data (R i) (R j) hS (rank_bound i) (rank_bound j)).bounded k l).trans ht)
    (axis_count d _ _) hpq⟩

lemma unit_size {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {U : Mat ι}
    (h : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h₁ : ‖U‖ * ‖U‖ = 1 := by rw [← Matrix.l2_opNorm_conjTranspose_mul_self,h]; exact CStarRing.norm_one
  nlinarith [norm_nonneg U]

/-- Two rows at fixed rapidities are exchanged by a unitary matrix. -/
lemma still_crossing (i j : RowIndex d) (a b : ℝ) :
    Nonempty (Strand.Crossing (X.line i (.still a)) (X.line j (.still b)) 1) := by
  let E := spectrum (R i) (R j) hS (rank_bound i) (rank_bound j)
  let C := chart (R i) (R j) hS (rank_bound i) (rank_bound j)
  have hu := (E.op_unitary (Channel.unit C (a-b))).1
  have hv : ‖(E.op (C.raw (a-b)))ᴴ‖ ≤ 1 := unit_size (by
    rw [conjTranspose_conjTranspose]
    exact (E.op_unitary (Channel.unit C (a-b))).2)
  exact ⟨{
    E := fun _ _ => E.op (C.raw (a-b))
    D := fun _ _ => (E.op (C.raw (a-b)))ᴴ
    exchange := .const _
    inverse := .const _
    star := fun _ _ => rfl
    unit := fun _ _ => hu
    swaps := fun _ _ => Channel.swaps
      (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
      (phases (R i) D hS (rank_bound i) (rank_bound site))
      (matches_chart (R j) D hS (rank_bound j) (rank_bound site))
      (phases (R j) D hS (rank_bound j) (rank_bound site))
      (matches_chart (R i) (R j) hS (rank_bound i) (rank_bound j))
      (phases (R i) (R j) hS (rank_bound i) (rank_bound j)) a b m
    large := le_rfl
    bound := fun _ _ _ _ => ⟨unit_size hu,hv⟩ }⟩

/-- The bound on the end terms of all rows over one rectangular spin. -/
def endSize (hS : IsDefiningSU S) (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
    (m : ℕ) [NeZero m] (c : Flows) : ℝ :=
  cellCost (square D hS (rank_bound site)) m c (gateCost site)

lemma endSize_nonneg : 0 ≤ endSize hS D m c :=
  mul_nonneg (mul_nonneg (pow_nonneg (by unfold gateCost; positivity) _)
    (mul_nonneg (chargeCost_nonneg c) (by positivity)))
    (pow_nonneg (by unfold gateCost; positivity) _)

lemma line_sized (i : RowIndex d) (p : Path) :
    (X.line i p).Sized (gateCost site^m) (endSize hS D m c) := rowStrand_sized

lemma still_sized (i : RowIndex d) (a : ℝ) :
    (X.line i (.still a)).Sized 1 (endSize hS D m c) where
  large := le_rfl
  gate _ _ _ _ := unit_size (cellGate (rowGate (rectangleRow hS D (R i)) a) m).unit_left
  inverse _ _ _ _ := by
    change ‖Ring.inverse (blockGate m ((rectangleRow hS D (R i)).U a))‖ ≤ 1
    rw [real_inverse]
    exact unit_size (by
      rw [conjTranspose_conjTranspose]
      exact (cellGate (rowGate (rectangleRow hS D (R i)) a) m).unit_right)
  out := (X.line_sized i (.still a)).out

/-- A list of rows at fixed rapidities. -/
def fixed (l : List (RowIndex d × ℝ)) : Strand g :=
  Strand.word (l.map fun a => X.line a.1 (.still a.2))

/-- The product of the operators of the rows. -/
def along (l : List (RowIndex d × ℝ)) : g.form.H →L[ℂ] g.form.H :=
  (l.map fun a => (X.cut a.1 a.2).T).prod

/-- The product of the partition ratios of the rows. -/
def weight (l : List (RowIndex d × ℝ)) : ℂ :=
  (l.map fun a => ratio (rectangleRow hS D (R a.1)) hc a.2).prod

lemma fixed_mass (l : List (RowIndex d × ℝ)) (u v : ℝ) :
    (X.fixed l).mass u v = weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l := by
  rw [fixed,Strand.word_mass,List.map_map]
  rfl

lemma fixed_sized (l : List (RowIndex d × ℝ)) :
    (X.fixed l).Sized 1 (l.length * endSize hS D m c) := by
  have := Strand.word_sized (b:=endSize hS D m c) (l.map fun a => X.line a.1 (.still a.2))
    fun A hA => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hA
      exact X.still_sized a.1 a.2
  rwa [List.length_map] at this

lemma fixed_crossing (l₁ l₂ : List (RowIndex d × ℝ)) :
    Nonempty (Strand.Crossing (X.fixed l₁) (X.fixed l₂) 1) := by
  have := Strand.word_left (κ:=1) (C:=X.fixed l₂) (l₁.map fun a => X.line a.1 (.still a.2))
    fun A hA => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hA
      have := Strand.word_right (κ:=1) (A:=X.line a.1 (.still a.2))
        (l₂.map fun a => X.line a.1 (.still a.2)) fun B hB => by
          obtain ⟨b,_,rfl⟩ := List.mem_map.mp hB
          exact X.still_crossing a.1 b.1 a.2 b.2
      rwa [one_pow] at this
  rwa [one_pow] at this

lemma moving_crossing (l : List (RowIndex d × ℝ)) (i : RowIndex d) (p : Path) :
    Nonempty (Strand.Crossing (X.fixed l) (X.line i p) ((17^((i.2+1)*d))^l.length)) := by
  have := Strand.word_left (κ:=17^((i.2+1)*d)) (C:=X.line i p)
    (l.map fun a => X.line a.1 (.still a.2)) fun A hA => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hA
      refine X.line_crossing a.1 i (min_le_right _ _) fun w hw z hz => ?_
      have := p.bound w hw z hz
      change |(((a.2:ℝ):ℂ) - p.r w z).im| ≤ 7/8
      rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]
      linarith
  rwa [List.length_map] at this

lemma fixed_op (l : List (RowIndex d × ℝ)) (u v : ℝ) : (X.fixed l).op u v = X.along l := by
  rw [fixed,Strand.word_op,List.map_map,along]
  refine (List.reverse_perm _).prod_eq' ?_
  rw [List.pairwise_reverse,List.pairwise_map]
  exact List.pairwise_of_forall fun a b => X.commute _ _ _ _

/-- A word followed by two copies of one row at the two moving rapidities. -/
def moving (l : List (RowIndex d × ℝ)) (i : RowIndex d) : Strand g :=
  (X.fixed l).join ((X.line i .first).join (X.line i .second))

lemma moving_mass (l : List (RowIndex d × ℝ)) (i : RowIndex d) (x y : ℝ) :
    (X.moving l i).mass x y = weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l *
      (ratio (rectangleRow hS D (R i)) hc (3/2*x : ℝ) *
        ratio (rectangleRow hS D (R i)) hc (3/2*y : ℝ)) := by
  rw [moving,Strand.join_mass,Strand.join_mass,fixed_mass]
  rfl

lemma moving_op (l : List (RowIndex d × ℝ)) (i : RowIndex d) (x y : ℝ) (e : g.form.H) :
    (X.moving l i).op x y e = X.along l ((X.cut i (3/2*x)).T ((X.cut i (3/2*y)).T e)) := by
  have h₁ : (X.moving l i).op x y =
      (X.cut i (3/2*y)).T * (X.cut i (3/2*x)).T * X.along l := by
    change ((X.cut i (3/2*y)).T ∘L (X.cut i (3/2*x)).T) ∘L (X.fixed l).op x y = _
    rw [fixed_op]; rfl
  have h₂ (a : ℝ) : Commute (X.cut i a).T (X.along l) := by
    refine Commute.list_prod_right _ _ fun T hT => ?_
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hT
    exact X.commute _ _ _ _
  rw [h₁,((h₂ _).mul_left (h₂ _)).eq,(X.commute i _ i _).eq]
  rfl

lemma moving_sized (l : List (RowIndex d × ℝ)) (i : RowIndex d) :
    (X.moving l i).Sized (gateCost site^m * gateCost site^m) (l.length * endSize hS D m c +
      (endSize hS D m c + gateCost site^m * endSize hS D m c * gateCost site^m)) := by
  have := (X.fixed_sized l).join ((X.line_sized i .first).join (X.line_sized i .second))
  simp only [one_mul,mul_one] at this
  exact this

/-- The size of the box of a local vector supported on `2r+1` sites. -/
lemma box_le (η : Bond (p^m)) {x : Loc (p^m)} {r : ℕ} (hx : Supported x r) {n : ℕ} (hn : r ≤ n) :
    ‖box η 1 x n‖ ≤ 2 * ((p^m:ℕ):ℝ)^(2*r+1) * ‖x‖ := by
  have h : ‖inBox n 0 x‖ ≤ ((p^m:ℕ):ℝ)^(2*r+1) * ‖x‖ := by
    have h' := hx.op_norm n 0 (by omega)
    rwa [Nat.cast_zero,neg_zero] at h'
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_one,mul_one]
  have h₂ : ‖gibbs (chainH η n) 1 (inBox n 0 x)‖ ≤ ((p^m:ℕ):ℝ)^(2*r+1) * ‖x‖ :=
    (norm_gibbs_le _ _ _ (η.HZ_conjTranspose _ _)).trans h
  linarith

/-- The matrix element of two moving rows between words of rows, on two local vectors, has a
holomorphic continuation. The logarithm of its bound is linear in the number of rows, in the
width of the moving rectangle and in the support of the vectors, and logarithmic in their size. -/
theorem word_kernel : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : Loc (p^m)) (r : ℕ), Supported x r →
    Supported y r → ∀ (l l' : List (RowIndex d × ℝ)) (i : RowIndex d),
      ∃ K : StripKernel (fun a b => ⟪X.along l (g.form.embed x),
          X.along l' ((X.cut i (3/2*a)).T ((X.cut i (3/2*b)).T (g.form.embed y)))⟫_ℂ *
        (weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l * (weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l' *
          (ratio (rectangleRow hS D (R i)) hc (3/2*a : ℝ) *
            ratio (rectangleRow hS D (R i)) hc (3/2*b : ℝ))))),
        ∀ w ∈ strip, ∀ z ∈ strip,
          ‖K.K w z‖ ≤ Real.exp (C * ((1 + l.length + l'.length) * (i.2+1))) *
            (((gateCost site^m * gateCost site^m)^(r+1))^8 *
              ((2 * ((p^m:ℕ):ℝ)^(2*r+1) * ‖x‖) * (2 * ((p^m:ℕ):ℝ)^(2*r+1) * ‖y‖))) := by
  let η := (square D hS (rank_bound site)).cellEnergy hc
  obtain ⟨C,hC,hc'⟩ := word_cost η (endSize hS D m c)
    (endSize hS D m c + gateCost site^m * endSize hS D m c * gateCost site^m)
    (gateCost site^m * gateCost site^m) d endSize_nonneg
  refine ⟨C,hC,fun x y r hx hy l l' i => ?_⟩
  have hM : 0 ≤ (2 * ((p^m:ℕ):ℝ)^(2*r+1) * ‖x‖) * (2 * ((p^m:ℕ):ℝ)^(2*r+1) * ‖y‖) := by
    positivity
  obtain ⟨E⟩ := X.fixed_crossing l l'
  obtain ⟨E₁⟩ := X.moving_crossing l i .first
  obtain ⟨E₂⟩ := X.moving_crossing l i .second
  obtain ⟨K,_,hK⟩ := Strand.overlap (E.append (E₁.append E₂)) (X.fixed_sized l)
    (X.moving_sized l' i) hx hy
    (M:=(2 * ((p^m:ℕ):ℝ)^(2*r+1) * ‖x‖) * (2 * ((p^m:ℕ):ℝ)^(2*r+1) * ‖y‖)) fun k hk =>
      mul_le_mul ((norm_siteHom _ _).trans (box_le η hx hk))
        ((norm_siteHom _ _).trans (box_le η hy hk)) (norm_nonneg _) (by positivity)
  have he : (fun a b : ℝ => ⟪(X.fixed l).op a b (g.form.embed x),
      (X.moving l' i).op a b (g.form.embed y)⟫_ℂ * ((X.fixed l).mass a b * (X.moving l' i).mass a b)) =
      fun a b => ⟪X.along l (g.form.embed x),
          X.along l' ((X.cut i (3/2*a)).T ((X.cut i (3/2*b)).T (g.form.embed y)))⟫_ℂ *
        (weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l * (weight (hS:=hS) (D:=D) (R:=R) (hc:=hc) l' *
          (ratio (rectangleRow hS D (R i)) hc (3/2*a : ℝ) *
            ratio (rectangleRow hS D (R i)) hc (3/2*b : ℝ)))) := by
    funext a b
    rw [fixed_op,moving_op,fixed_mass,moving_mass]
  rw [← he]
  exact ⟨K,fun w hw z hz => (hK w hw z hz).trans (hc' _ _ _ _ _ hM)⟩

end Rows
end Rectangles

end Kpz.ThermalPressure.Kernel
