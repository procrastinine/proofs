import Kpz.ThermalPressure.KernelAbsorb
import Kpz.ThermalPressure.KernelFamily

/-!
# Double rows at conjugate rapidities

The product of a rectangular row with itself, at two real rapidities, has
matrix elements between local vectors that extend to complex rapidities.
At a conjugate pair in the strip they are the matrix elements of one
isometry, which is the row of the two gates in a basis where their product is
unitary. The matrix elements of the inverse rows extend as well. This
gives the continuation property required of a row family, at every
rectangular site and every finite temperature.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open Kpz.ThermalCurrent.Laurent (Swaps)
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {c : Flows}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : LaxFamily.Rep G ι}
  {J I J' I' : Type} [Fintype J] [Fintype I] [Fintype J'] [Fintype I']
  {P : PairSpectrum A V J} {C : Coordinates J I}
  {S : PairSpectrum A A J'} {C' : Coordinates J' I'} {s : ℕ}

/-- A basis in which two rows at conjugate rapidities are unitary, compatible with the spin. -/
theorem conjugate_metric (h : C.Matches P) (hp : Phases C) (e : C'.Matches S) (ep : Phases C')
    (hz : spectralGate S C' 0 = swapM) (hw : Wide C' s) {z : ℂ} (hs : z ∈ strip) :
    ∃ L D : Mat (ι × ι), Metric (Channel.row Q h hp) (Channel.row Q h hp) z (conj z) L D ∧
      ∀ a, Commute L (siteL A a + siteR A a) := by
  have hzi : |z.im| < 1/2 := hs
  have hre := Complex.re_add_im z
  have hcz : conj z = (z.re:ℂ) - z.im*Complex.I := by
    apply Complex.ext <;> simp
  rcases le_total 0 z.im with h₀|h₀
  · rw [abs_of_nonneg h₀] at hzi
    have hm := upper_metric Q hw h₀ hzi h hp e ep hz z.re
    rw [hre,← hcz] at hm
    exact ⟨_,_,hm,S.op_inv _⟩
  · rw [abs_of_nonpos h₀] at hzi
    have hm := lower_metric Q hw (neg_nonneg.mpr h₀) hzi h hp e ep hz z.re
    have h₁ : (z.re:ℂ) + ((-z.im:ℝ):ℂ)*Complex.I = conj z := by rw [hcz]; push_cast; ring
    have h₂ : (z.re:ℂ) - ((-z.im:ℝ):ℂ)*Complex.I = z := by
      apply Complex.ext <;> simp
    rw [h₁,h₂] at hm
    exact ⟨_,_,hm,S.op_inv _⟩

/-- The row of the unitary pair at conjugate rapidities. -/
theorem conjugate_cut (h : C.Matches P) (hp : Phases C) (e : C'.Matches S) (ep : Phases C')
    (hz : spectralGate S C' 0 = swapM) (hw : Wide C' s) (hv : 0 < V.cT)
    (hc : width c + 1 ≤ m) (g : GibbsLimit (Q.cellEnergy hc) 1) {v : Fin N → ℝ}
    (hv₀ : V.act v ≠ 0) {z : ℂ} (hs : z ∈ strip) :
    ∃ (L D : Mat (ι × ι)) (M : Metric (Channel.row Q h hp) (Channel.row Q h hp) z (conj z) L D)
      (X : g.PhysicalCut (cellSpin (V.act v) m)),
      Realizes (cellGate M.site m) (auxHom ι ι (A.act v) + siteHom ι ι (A.act v)) X ∧
      ∀ T : Train (Q.cellEnergy hc) (cellGate M.site m), T.Compresses g X.T := by
  obtain ⟨L,D,M,hl⟩ := conjugate_metric (Q:=Q) h hp e ep hz hw hs
  have hs' : conj z ∈ strip := by
    change |(conj z).im| < 1/2
    rwa [Complex.conj_im,abs_neg]
  obtain ⟨X,hx⟩ := pair_cut (equal_apart e ep hz) hv h hp h hp M hs hs' hl hc g hv₀
  exact ⟨L,D,M,X,hx⟩

/-- Overlaps of local vectors transported by one row extend to both strips. -/
theorem row_overlap (h : C.Matches P) (hp : Phases C) (e : C'.Matches S) (ep : Phases C')
    (hr : Reflective (Channel.row Q h hp))
    (hn : 0 < N) (ha : 0 < A.cT) (hv : 0 < V.cT)
    (hc : width c + 1 ≤ m) (g : GibbsLimit (Q.cellEnergy hc) 1) {q : One (d^m)} {M : Mat ι}
    {X : ℝ → g.PhysicalCut q} (hx : ∀ u, Realizes (cellGate (Channel.gate P C u) m) M (X u))
    (x y : Loc (d^m)) :
    Nonempty (StripKernel (fun u v => ⟪(X u).T (g.form.embed x),(X v).T (g.form.embed y)⟫_ℂ)) := by
  have h₁ (u v : ℝ) : exchangeInv S C' ((u:ℂ)-v) = (exchange S C' ((u:ℂ)-v))ᴴ := by
    rw [← Complex.ofReal_sub,exchange_star,exchange,raw_real]
  have h₂ (u v : ℝ) : (exchange S C' ((u:ℂ)-v))ᴴ * exchange S C' ((u:ℂ)-v) = 1 := by
    rw [← Complex.ofReal_sub,exchange,raw_real]
    exact (S.op_unitary (Channel.unit C' (u-v))).1
  have h₃ (u v : ℝ) : Swaps (exchange S C' ((u:ℂ)-v)) (cellGate (Channel.gate P C u) m).R
      (cellGate (Channel.gate P C v) m).R := by
    rw [← Complex.ofReal_sub]
    exact Channel.swaps h hp h hp e ep u v m
  refine swap_kernel (R:=Channel.row Q h hp) (S:=Channel.row Q h hp) hr hr hc g
    (E:=fun w z => exchange S C' (w-z)) (B:=fun w z => exchangeInv S C' (w-z))
    (StripField.difference (exchange_differentiable S ep).1)
    (StripField.difference (exchange_differentiable S ep).2) h₁ h₂ h₃ (fun u => ?_) (fun u => ?_)
    (fun u y => (hx u).action y) (fun u y => (hx u).action y) x y
  · exact (Channel.gate_fresh h hn ha hv u m _ 1).buffered
  · exact (Channel.gate_fresh h hn ha hv u m _ 1).buffered

end

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

variable (hS D R hc g v) in
/-- Rows of the unitary pairs at conjugate rapidities, for all rectangles. -/
structure DoubleRows where
  left : ∀ i : RowIndex d, ∀ z ∈ strip, Mat (ι i × ι i)
  right : ∀ i : RowIndex d, ∀ z ∈ strip, Mat (ι i × ι i)
  metric : ∀ i z (hz : z ∈ strip), Metric (rectangleRow hS D (R i)) (rectangleRow hS D (R i))
    z (conj z) (left i z hz) (right i z hz)
  cut : ∀ (_ : RowIndex d), ∀ z ∈ strip, g.PhysicalCut (cellSpin ((spin hS D).act v) m)
  realizes : ∀ i z (hz : z ∈ strip), Realizes (cellGate (metric i z hz).site m)
    (auxHom (ι i) (ι i) ((unitScale ((R i).aux S hS (rank_bound i))).act v) +
      siteHom (ι i) (ι i) ((unitScale ((R i).aux S hS (rank_bound i))).act v)) (cut i z hz)
  compresses : ∀ i z (hz : z ∈ strip), ((metric i z hz).train hc).Compresses g (cut i z hz).T

theorem double_rows (hv : v ≠ 0) : Nonempty (DoubleRows hS D R hc g v) := by
  have hp := spin_positive hS D
  have hk (i : RowIndex d) (z : ℂ) (hz : z ∈ strip) := conjugate_cut (Q:=square D hS (rank_bound site))
    (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (phases (R i) D hS (rank_bound i) (rank_bound site))
    (matches_chart (R i) (R i) hS (rank_bound i) (rank_bound i))
    (phases (R i) (R i) hS (rank_bound i) (rank_bound i)) (at_zero (R i) hS (rank_bound i))
    (wide_chart (heights (R i) (R i) hS (rank_bound i) (rank_bound i))) hp hc g
    ((spin hS D).act_ne_zero hp v hv) hz
  choose L D' M X h₁ h₂ using hk
  exact ⟨⟨L,D',M,X,h₁,fun i z hz => h₂ i z hz _⟩⟩

lemma unitary_overlap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U W : H →L[ℂ] H} (hw : W ∈ unitary (H →L[ℂ] H))
    (h : Commute U W) (x : H) : ⟪W x,U x⟫_ℂ = ⟪U.adjoint x,W.adjoint x⟫_ℂ := by
  have h₁ : W.adjoint * U = U * W.adjoint := by
    have hl : W.adjoint * W = 1 := hw.1
    have hr : W * W.adjoint = 1 := hw.2
    calc
      _ = W.adjoint * U * (W * W.adjoint) := by rw [hr,mul_one]
      _ = W.adjoint * (U * W) * W.adjoint := by simp only [mul_assoc]
      _ = (W.adjoint * W) * U * W.adjoint := by rw [h.eq]; simp only [mul_assoc]
      _ = _ := by rw [hl,one_mul]
  rw [← ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (⟪x,·⟫_ℂ) (congrArg (fun T : H →L[ℂ] H => T x) h₁)

namespace Rows

/-- The value of the double row on the charge at conjugate rapidities. -/
def double (Y : DoubleRows hS D R hc g v) (i : RowIndex d) (z : ℂ) : g.form.H := by
  classical
  exact if hz : z ∈ strip then (Y.cut i z hz).T (cellCharge hS D hc g v) else 0

lemma double_at (Y : DoubleRows hS D R hc g v) (i : RowIndex d) {z : ℂ} (hz : z ∈ strip) :
    double Y i z = (Y.cut i z hz).T (cellCharge hS D hc g v) := dite_eq_left hz

/-- Overlaps of a local vector moved by adjoint rows extend to the strip. -/
theorem adjoint_kernel (X : Rows hS D R hc g v) (hv : v ≠ 0) (i : RowIndex d) (x : Loc (p^m)) :
    Nonempty (StripKernel (fun u w => ⟪((X.family hv).R i u).adjoint (g.form.embed x),
      ((X.family hv).R i w).adjoint (g.form.embed x)⟫_ℂ)) := by
  have hp := spin_positive hS D
  have hr := rectangle_reflective hS D (R i)
  obtain ⟨K⟩ := row_overlap (Q:=square D hS (rank_bound site))
    (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (phases (R i) D hS (rank_bound i) (rank_bound site))
    (matches_chart (R i) (R i) hS (rank_bound i) (rank_bound i))
    (phases (R i) (R i) hS (rank_bound i) (rank_bound i)) hr (spin_count hS)
    (register_positive hS (R i)) hp hc g (X.realizes i) x x
  refine ⟨⟨fun w z => K.K z w,fun u w => ?_,K.right,K.left,
    K.continuous.comp continuous_swap.continuousOn fun q hq => ⟨hq.2,hq.1⟩⟩⟩
  rw [K.real]
  change ⟪(X.cut i w).T _,(X.cut i u).T _⟫_ℂ =
    ⟪((X.cut i u).T).adjoint _,((X.cut i w).T).adjoint _⟫_ℂ
  have hw := (X.family hv).unit i w
  have hq := (X.family hv).rows i u i w
  exact unitary_overlap hw hq _

/-- The matrix elements of the rows and of the double rows extend to the strip. -/
theorem paired (X : Rows hS D R hc g v) (hv : v ≠ 0) (Y : DoubleRows hS D R hc g v) :
    (X.family hv).Paired (double Y) := by
  have hp := spin_positive hS D
  refine ⟨Set.range g.form.embed,g.form.dense,⟨_,rfl⟩,?_⟩
  rintro i _ ⟨x,rfl⟩
  have hr := rectangle_reflective hS D (R i)
  constructor
  · exact X.adjoint_kernel hv i x
  · intro z hz
    have hz' : conj z ∈ strip := by
      change |(conj z).im| < 1/2
      rwa [Complex.conj_im,abs_neg]
    obtain ⟨K,hK⟩ := double_kernel hr hr hc g (X.compresses i) (X.compresses i) x
      (spinDensity (cellSpin ((spin hS D).act v) m))
    refine ⟨K,?_⟩
    rw [hK z hz (conj z) hz' _ _ (Y.metric i z hz) _ (Y.compresses i z hz),double_at Y i hz]
    rfl

end Rows

end Kpz.ThermalPressure.Kernel
