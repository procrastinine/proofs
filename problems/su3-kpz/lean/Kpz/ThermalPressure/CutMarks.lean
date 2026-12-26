import Kpz.ThermalPressure.CutSample

/-!
# The thermal cost of a sample

For every sample outside the exceptional set of the tracial comparison, the
squared distance of the vectors of the two signed lists is close to the
classical cost of the sample. The error has the same form as the error of
the tracial comparison.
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

section Trace

lemma traceCost_scale {κ : Type} [Fintype κ] [DecidableEq κ] (W A H : Mat κ) (r : ℝ) :
    traceCost W ((r:ℂ) • A) ((r:ℂ) • H) = r^2 * traceCost W A H := by
  have h (z : ℂ) : ((r:ℂ)*(r:ℂ)*z).re = r^2 * z.re := by
    rw [← Complex.ofReal_mul,Complex.re_ofReal_mul]; ring
  rw [traceCost_square,traceCost_square]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,ntr_smul,h]
  ring

variable {X : Type*} {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {N R : ℝ} {s : Sample X}

/-- The tracial cost of the signed lists of a separated sample. -/
theorem sample_trace (A B P : Set X) (a : X → ℕ) (l : X → RowLabel)
    (q : Matrix (Fin d) (Fin d) ℂ) (ha : ∀ i, sampleMarks a s i ≤ d)
    (ha₁ : ∀ i, 1 ≤ sampleMarks a s i) (hm : ∀ i : Fin s.1, s.2 i.val ∈ A ↔ s.2 i.val ∈ B)
    (hg : Geometry (sampleMarks l s) R N) (hq : q.IsHermitian) (ht : trace q = 0) :
    |traceCost (blockUnitary (registerGates hS ha (sampleMarks l s) N) (positiveList A P s)
        (negativeList A P s)) (exteriorCharge ha (sampleMarks l s) N q (positiveList A P s))
        (exteriorCharge ha (sampleMarks l s) N q (negativeList A P s)) / N^2 -
      classicalSample B P a l q s| ≤
        costConstant q * (1+(s.1:ℝ))^14 * R^15 * N^(-(1:ℝ)/6) := by
  have hn : (positiveList A P s ++ negativeList A P s).Nodup := signedLists_nodup A P s
  have hs := hg.separated hn
  have h := rectangular_cost (registerGates hS ha (sampleMarks l s) N)
    (planeLaws_invariant d (sampleMarks a s)) hg (exteriorRows_moments ha (sampleMarks l s) N) hn
    (orderPlanes_spec (sampleMarks a s) (positiveList A P s) (negativeList A P s) hs) hq ht
    (fun i hi j hj => registerGates_exchange hS ha (sampleMarks l s) ha₁ hg.scale_pos
      (fun k => Nat.le_floor (by simpa using hg.unrounded k))
      (by rintro rfl; exact (List.nodup_append.mp hn).2.2 i hi i hj rfl))
  rw [exteriorRows_charge ha (sampleMarks l s) N ht,exteriorRows_charge ha (sampleMarks l s) N ht,
    ← Complex.ofReal_inv,traceCost_scale,Fintype.card_fin] at h
  have h₁ : classicalSample B P a l q s = classicalCost (planeLaws d (sampleMarks a s))
      (sampleMarks l s) q (positiveList A P s) (negativeList A P s)
      (orderPlanes (sampleMarks a s) (positiveList A P s) (negativeList A P s) d hs) := by
    rw [classicalSample, ← positiveList_congr P hm, negativeList, ← positiveList_congr Pᶜ hm]
    exact planeCost_eq (sampleMarks a s) q _ _ hs
  rw [h₁,div_eq_inv_mul,← inv_pow]
  exact h

end Trace

section Lists
variable {X : Type*} {A P : Set X} {s : Sample X}

/-- The marks of a signed list, as elements of the set of active marks. -/
def activeList (A P : Set X) (s : Sample X) : List {i : Fin s.1 // s.2 i.val ∈ A} :=
  (positiveList A P s).attach.map fun i => ⟨i.1,(mem_positiveList.mp i.2).1⟩

lemma activeList_map : (activeList A P s).map Subtype.val = positiveList A P s := by
  rw [activeList,List.map_map]
  exact List.attach_map_subtype_val _

end Lists

section Marks
variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {site : RowIndex d} {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ} (X : ExteriorRows hS D hc g v)
  {Y : Type*} [MeasurableSpace Y] {Q : Matrix (Fin d) (Fin d) ℂ} {Ψ : ℝ → ℝ → ℝ → ℝ}
  {q : ℕ} {H N ε R x t : ℝ} (w : CoupledDistribution Y Q Ψ q H N ε R x t)

/-- The operator of the row selected by a mark. -/
def markMove (y : Y) : g.form.H →L[ℂ] g.form.H := rowMove X (w.idx y).1 (N * (w.l y).v)

/-- The transported charge of the row selected by a mark. -/
def markCharge (y : Y) : g.form.H := rowSpin X (w.idx y).1 (N * (w.l y).v)

/-- The difference of the vectors of the two signed lists of a sample. -/
def sampleSpin (s : Sample Y) : g.form.H :=
  wordSpin (fun i : Fin s.1 => markMove X w (s.2 i.val)) (fun i => markCharge X w (s.2 i.val))
      (positiveList w.A w.P s) -
    wordSpin (fun i : Fin s.1 => markMove X w (s.2 i.val)) (fun i => markCharge X w (s.2 i.val))
      (negativeList w.A w.P s)

lemma widths_off {s : Sample Y} (hs : s ∉ excludedMarks (fun x => (w.l x).v) w.W R)
    (he : 0 < ε) (hN : 8 ≤ N*ε) (i : Fin s.1) :
    N*ε/4 ≤ Scatter.width N (w.l (s.2 i.val)) ∧ (Scatter.width N (w.l (s.2 i.val)) : ℝ) ≤ 3*(N*ε) := by
  obtain ⟨h₁,h₂⟩ := w.band _ (matched_off_excluded hs i)
  have hN₀ : 0 < N := by
    by_contra! h
    nlinarith
  have h₃ : 0 ≤ N * (w.l (s.2 i.val)).r := mul_nonneg hN₀.le (w.l (s.2 i.val)).positive.le
  have h₄ := Nat.lt_floor_add_one (N * (w.l (s.2 i.val)).r)
  have h₅ := Nat.floor_le h₃
  have h₆ := mul_le_mul_of_nonneg_left h₁ hN₀.le
  have h₇ := mul_le_mul_of_nonneg_left h₂ hN₀.le
  unfold Scatter.width
  constructor <;> linarith

variable {X w} in
/-- A crude bound for the vector of a sample. -/
lemma sampleSpin_bound {C U : ℝ} (hC : 0 ≤ C)
    (hx : ∀ i u, ‖rowSpin X i u‖ ≤ C * Fusion.width i) {s : Sample Y}
    (hw : ∀ i : Fin s.1, s.2 i.val ∈ w.A → (Scatter.width N (w.l (s.2 i.val)) : ℝ) ≤ U)
    (hU : 0 ≤ U) : ‖sampleSpin X w s‖ ≤ s.1 * (C * U) := by
  have hV : ∀ (i : Fin s.1) y, ‖markMove X w (s.2 i.val) y‖ ≤ ‖y‖ :=
    fun i y => (rowMove_norm X _ _ y).le
  have hb (P' : Set Y) : ∀ i ∈ positiveList w.A P' s, ‖markCharge X w (s.2 i.val)‖ ≤ C*U := by
    intro i hi
    have hA := (mem_positiveList.mp hi).1
    refine (hx _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine le_trans (le_of_eq ?_) (hw i hA)
    rw [Fusion.width,← w.idx_width _ hA]
    push_cast
    rfl
  have h₁ := wordSpin_norm hV (hb w.P)
  have h₂ := wordSpin_norm hV (hb w.Pᶜ)
  have h₃ : ((positiveList w.A w.P s).length : ℝ) + (negativeList w.A w.P s).length ≤ s.1 := by
    exact_mod_cast signedLists_size w.A w.P s
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h₃ (mul_nonneg hC hU)

/-- The error terms of the comparison of the two states, in terms of the rate of the classical
comparison. -/
lemma sample_arith {C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K) : ∃ D : ℝ, 0 < D ∧
    ∀ {N ε R T : ℝ} {j : ℕ}, 0 < ε → 4/ε ≤ R → R ≤ N/2 → 1 ≤ R → 0 ≤ T → (1/2:ℝ)^j ≤ 1/N →
      (j:ℝ) ≤ 2 + 2*Real.log N →
      (C * ((1/2)^j + T/(N*ε/4)) * (T*(3*(N*ε)))^2 + C*(K*j+2)*(T*(3*(N*ε))))/N^2 ≤
        D * (1+T)^14 * ε^2 * (R^15 * N^(-(1:ℝ)/6)) + D * (1+T)^14 * ε * (R^15 * N^(-(1:ℝ)/6)) := by
  refine ⟨9*C*2 + 3*C*(14*K+2),by positivity,?_⟩
  intro N ε R T j hε hR hRN hR₁ hT hj hj'
  have hN : 2 ≤ N := by linarith
  have hN₀ : 0 < N := by linarith
  obtain ⟨ρ,hρ⟩ : ∃ ρ, ρ = R^15 * N^(-(1:ℝ)/6) := ⟨_,rfl⟩
  have h₁ : 1/N ≤ N^(-(1:ℝ)/6) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hp : 0 < N^(-(1:ℝ)/6) := Real.rpow_pos_of_pos hN₀ _
  have h₂ : N^(-(1:ℝ)/6) ≤ ρ := by
    rw [hρ]
    exact le_mul_of_one_le_left hp.le (one_le_pow₀ hR₁)
  have h₃ : R/N ≤ ρ := by
    rw [hρ,div_eq_mul_one_div]
    exact mul_le_mul (le_self_pow₀ hR₁ (by norm_num)) h₁ (by positivity) (by positivity)
  have h₄ : 1/(N*ε/4) ≤ ρ := by
    refine le_trans ?_ h₃
    rw [div_le_div_iff₀ (by positivity) hN₀]
    have := (div_le_iff₀ hε).mp hR
    nlinarith
  have h₅ : (K*j+2)/N ≤ (14*K+2)*ρ := by
    have hl : Real.log N ≤ N^(5/6:ℝ)/(5/6) := Real.log_le_rpow_div hN₀.le (by norm_num)
    have he : N^(5/6:ℝ)*(1/N) = N^(-(1:ℝ)/6) := by
      rw [one_div,← Real.rpow_neg_one,← Real.rpow_add hN₀]
      norm_num
    have h₆ : (1:ℝ) ≤ N^(5/6:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h₇ : K*j+2 ≤ (14*K+2)*N^(5/6:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hj' hK]
    calc _ = (K*j+2)*(1/N) := by ring
      _ ≤ (14*K+2)*N^(5/6:ℝ)*(1/N) := mul_le_mul_of_nonneg_right h₇ (by positivity)
      _ = (14*K+2)*N^(-(1:ℝ)/6) := by rw [mul_assoc,he]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hT₁ : 1 ≤ 1+T := by linarith
  have h₈ : T^2 ≤ (1+T)^13 := (pow_le_pow_left₀ hT (by linarith) 2).trans
    (pow_le_pow_right₀ hT₁ (by norm_num))
  have h₉ : T ≤ (1+T)^14 := by
    calc T ≤ 1+T := by linarith
      _ ≤ _ := le_self_pow₀ hT₁ (by norm_num)
  have hρ₀ : 0 < ρ := hp.trans_le h₂
  have ha : (1/2:ℝ)^j + T/(N*ε/4) ≤ (1+T)*(2*ρ) := by
    have : T/(N*ε/4) ≤ T*ρ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h₄ hT
    nlinarith [hj.trans (h₁.trans h₂)]
  rw [← hρ]
  calc _ = 9*C*((1/2)^j + T/(N*ε/4))*T^2*ε^2 + 3*C*((K*j+2)/N)*T*ε := by
        field_simp
        ring
    _ ≤ 9*C*((1+T)*(2*ρ))*(1+T)^13*ε^2 + 3*C*((14*K+2)*ρ)*(1+T)^14*ε := by gcongr
    _ = (9*C*2)*(1+T)^14*ε^2*ρ + (3*C*(14*K+2))*(1+T)^14*ε*ρ := by ring
    _ ≤ _ := by
      have hx : 0 ≤ 9*C*2 := by positivity
      have hy : 0 ≤ 3*C*(14*K+2) := by positivity
      gcongr <;> linarith

omit [MeasurableSpace Y] in
lemma activeList_size {A P : Set Y} (s : Sample Y) :
    ((activeList A P s ++ activeList A Pᶜ s).length : ℝ) ≤ s.1 := by
  have h₁ := signedLists_size A P s
  have h₂ (P' : Set Y) : (activeList A P' s).length = (positiveList A P' s).length := by
    rw [← activeList_map,List.length_map]
  rw [List.length_append,h₂,h₂]
  exact_mod_cast h₁

omit [MeasurableSpace Y] in
lemma activeList_nodup {A P : Set Y} (s : Sample Y) :
    (activeList A P s ++ activeList A Pᶜ s).Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  rw [List.map_append,activeList_map,activeList_map]
  exact signedLists_nodup A P s

variable (hS D hc) in
/-- The comparison of the two states for the lists of a sample. -/
theorem sample_rows (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, 0 < C ∧ ∀ (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1)
      (X : ExteriorRows hS D hc g v) {Y : Type*} [MeasurableSpace Y] {Ψ : ℝ → ℝ → ℝ → ℝ}
      {Q : Matrix (Fin d) (Fin d) ℂ} {q : ℕ} {H N ε R x t : ℝ}
      (w : CoupledDistribution Y Q Ψ q H N ε R x t), 0 < ε → 8 ≤ N*ε →
      ∀ s ∉ excludedMarks (fun y => (w.l y).v) w.W R, C * s.1 ≤ N*ε/4 → ∀ {j : ℕ}, 1 ≤ j →
      ∀ ha : ∀ i, sampleMarks w.a s i ≤ d,
        |‖sampleSpin X w s‖^2/2 - traceCost (blockUnitary (registerGates hS ha
            (sampleMarks w.l s) N) (positiveList w.A w.P s) (negativeList w.A w.P s))
          (exteriorCharge ha (sampleMarks w.l s) N (S.V.act (Real.sqrt 2 • v))
            (positiveList w.A w.P s))
          (exteriorCharge ha (sampleMarks w.l s) N (S.V.act (Real.sqrt 2 • v))
            (negativeList w.A w.P s))| ≤
          C * ((1/2)^j + s.1/(N*ε/4)) * (s.1*(3*(N*ε)))^2 + C*(K*j+2)*(s.1*(3*(N*ε))) := by
  obtain ⟨K,_,C,hC,h⟩ := rows_cost hS D hc v
  refine ⟨K,Nat.cast_nonneg _,C,hC,?_⟩
  intro g X Y _ Ψ Q q H N ε R x t w hε h8 s hs hcase j hj ha
  have hN₀ : 0 < N := by
    by_contra! h
    nlinarith
  have hwd := widths_off w hs hε h8
  have hlen := activeList_size (A := w.A) (P := w.P) s
  have hcost := h g (α := Fin s.1) (ι := {i : Fin s.1 // s.2 i.val ∈ w.A})
    (a := sampleMarks w.a s) ha (sampleMarks w.l s) (N := N)
    (π := Subtype.val) Subtype.val_injective (activeList_nodup (A := w.A) (P := w.P) s)
    (V := fun i => markMove X w (s.2 i.1.val)) (x := fun i => markCharge X w (s.2 i.1.val))
    (U₀ := N*ε/4) (U₁ := 3*(N*ε)) (by linarith) (fun i => (hwd i.1).1) (fun i => (hwd i.1).2)
    (fun i => exterior_transports X hv (w.idx (s.2 i.1.val)).1 _ (w.upper _)
      (w.idx_height _ i.2) (w.idx_width _ i.2))
    ((mul_le_mul_of_nonneg_left hlen hC.le).trans hcase) hj
  rw [wordSpin_map (V := fun i : Fin s.1 => markMove X w (s.2 i.val))
      (x := fun i : Fin s.1 => markCharge X w (s.2 i.val)) Subtype.val (activeList w.A w.P s),
    wordSpin_map (V := fun i : Fin s.1 => markMove X w (s.2 i.val))
      (x := fun i : Fin s.1 => markCharge X w (s.2 i.val)) Subtype.val (activeList w.A w.Pᶜ s),
    activeList_map,activeList_map] at hcost
  refine hcost.trans ?_
  have hU : 0 ≤ 3*(N*ε) := by positivity
  gcongr

lemma exists_exponent {N : ℝ} (hN : 1 ≤ N) :
    ∃ j : ℕ, 1 ≤ j ∧ (1/2:ℝ)^j ≤ 1/N ∧ (j:ℝ) ≤ 2 + 2*Real.log N := by
  have hN₀ : 0 < N := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  have h₁ : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) hN
  refine ⟨⌈Real.logb 2 N⌉₊+1,by omega,?_,?_⟩
  · rw [one_div,inv_pow,one_div]
    refine inv_anti₀ hN₀ ?_
    calc N = (2:ℝ)^(Real.logb 2 N) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hN₀).symm
      _ ≤ (2:ℝ)^((⌈Real.logb 2 N⌉₊+1:ℕ):ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          linarith [Nat.le_ceil (Real.logb 2 N)]
      _ = _ := Real.rpow_natCast _ _
  · push_cast
    have h₂ := (Nat.ceil_lt_add_one h₁).le
    have h₃ : Real.logb 2 N ≤ 2*Real.log N := by
      rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.log_two_gt_d9]
    linarith

lemma good_arith {A B D L N Z J ε ρ T : ℝ} (hD : 0 ≤ D) (hN : 0 < N) (hε : 0 < ε) (hu : ε < 1/4)
    (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (h₁ : |A - Z| ≤ B)
    (h₂ : B/N^2 ≤ D*(1+T)^14*ε^2*ρ + D*(1+T)^14*ε*ρ) (h₃ : |Z/N^2 - J| ≤ L*(1+T)^14*ρ) :
    |A/N^2 - J| ≤ (2*D+L)*(1+T)^14*ρ := by
  have h₄ : |A/N^2 - Z/N^2| ≤ B/N^2 := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < N^2)]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  obtain ⟨W,hW⟩ : ∃ W, W = D*(1+T)^14*ρ := ⟨_,rfl⟩
  have h₅ : 0 ≤ W := by rw [hW]; positivity
  have h₆ : D*(1+T)^14*ε^2*ρ + D*(1+T)^14*ε*ρ = W*ε^2 + W*ε := by rw [hW]; ring
  have h₇ : W*ε^2 ≤ W*1 := mul_le_mul_of_nonneg_left (by nlinarith) h₅
  have h₈ : W*ε ≤ W*1 := mul_le_mul_of_nonneg_left (by linarith) h₅
  have h₉ : (2*D+L)*(1+T)^14*ρ = 2*W + L*(1+T)^14*ρ := by rw [hW]; ring
  rw [h₉]
  linarith [abs_sub_le (A/N^2) (Z/N^2) J]

/-- When the widths are not large compared with the number of rows, the error terms exceed the
crude bounds. -/
lemma crude_arith {C D T N ε R z y : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hT : 0 ≤ T) (hε : 0 < ε)
    (hl : 4/ε ≤ R) (hR : 1 ≤ R) (hr : R ≤ N/2) (hcase : N*ε/4 < C*T)
    (h : |z - y| ≤ D*(1+T)^2) :
    |z - y| ≤ 4*C*D*(1+T)^14*(R^15*N^(-(1:ℝ)/6)) := by
  have hN₀ : 0 < N := by linarith
  obtain ⟨ρ,hρ⟩ : ∃ ρ, ρ = R^15 * N^(-(1:ℝ)/6) := ⟨_,rfl⟩
  have hρ₀ : 0 < ρ := by
    rw [hρ]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos hN₀ _)
  rw [← hρ]
  have h₁ : 1 ≤ 4*C*(T*ρ) := by
    have h₂ : 1/(N*ε/4) ≤ ρ := by
      have h₃ : 1/N ≤ N^(-(1:ℝ)/6) := by
        rw [one_div,← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h₄ : R/N ≤ ρ := by
        rw [hρ,div_eq_mul_one_div]
        exact mul_le_mul (le_self_pow₀ hR (by norm_num)) h₃ (by positivity) (by positivity)
      refine le_trans ?_ h₄
      rw [div_le_div_iff₀ (by positivity) hN₀]
      have := (div_le_iff₀ hε).mp hl
      nlinarith
    rw [div_le_iff₀ (by positivity)] at h₂
    have h₅ : 0 ≤ C*T*ρ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcase.le hρ₀.le]
  have h₆ : (1+T)^2*T ≤ (1+T)^14 := by
    calc (1+T)^2*T ≤ (1+T)^2*(1+T)^12 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (show T ≤ 1+T by linarith).trans (le_self_pow₀ (by linarith) (by norm_num))
      _ = _ := by ring
  refine h.trans ?_
  calc _ ≤ D*(1+T)^2*(4*C*(T*ρ)) := le_mul_of_one_le_right (by positivity) h₁
    _ = 4*C*D*((1+T)^2*T)*ρ := by ring
    _ ≤ 4*C*D*(1+T)^14*ρ := by gcongr

variable (hS D hc) in
/-- The vector of a sample has a cost of order one, up to the square of the number of marks. -/
theorem sample_crude (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1)
      (X : ExteriorRows hS D hc g v) {Y : Type*} [MeasurableSpace Y] {Ψ : ℝ → ℝ → ℝ → ℝ}
      {Q : Matrix (Fin d) (Fin d) ℂ} {q : ℕ} {H N ε R x t : ℝ}
      (w : CoupledDistribution Y Q Ψ q H N ε R x t), 0 < N → ∀ s : Sample Y,
      ‖sampleSpin X w s‖^2/2/N^2 ≤ C*(1+(s.1:ℝ))^2 := by
  obtain ⟨E,hE,hb⟩ := rowSpin_bound hS D hc v hv
  refine ⟨E^2,by positivity,?_⟩
  intro g X Y _ Ψ Q q H N ε R x t w hN s
  have h₂ := sampleSpin_bound (X := X) (w := w) hE.le (hb g X) (s := s)
    (fun i hi => w.width_le _ hi) hN.le
  have hT₀ : (0:ℝ) ≤ s.1 := Nat.cast_nonneg _
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  rw [div_div,div_le_iff₀ (by positivity)]
  refine h₄.trans ?_
  have h₆ : (s.1:ℝ)^2 ≤ (1+(s.1:ℝ))^2 := pow_le_pow_left₀ hT₀ (by linarith) 2
  calc _ = E^2*N^2*(s.1:ℝ)^2 := by ring
    _ ≤ E^2*N^2*(1+(s.1:ℝ))^2 := by gcongr
    _ ≤ _ := by nlinarith [show 0 ≤ E^2*N^2*(1+(s.1:ℝ))^2 by positivity]

variable (hS D hc) in
/-- **The thermal cost of a sample.** Outside the exceptional set, the cost of the signed list in
the thermal state is the classical cost of the sample, up to an error that has the same form as in
the tracial state. -/
theorem sample_cost (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1)
      (X : ExteriorRows hS D hc g v) {Y : Type*} [MeasurableSpace Y] {Ψ : ℝ → ℝ → ℝ → ℝ}
      {Q : Matrix (Fin d) (Fin d) ℂ} {q : ℕ} {H N ε R x t : ℝ}
      (w : CoupledDistribution Y Q Ψ q H N ε R x t),
      Q = S.V.act (Real.sqrt 2 • v) → 0 < ε → ε < 1/4 → 4/ε ≤ R → R ≤ N/2 →
      ∀ s ∉ excludedMarks (fun y => (w.l y).v) w.W R,
        |‖sampleSpin X w s‖^2/2/N^2 - classicalSample w.B w.P w.a w.l Q s| ≤
          C*(1+(s.1:ℝ))^14*(R^15*N^(-(1:ℝ)/6)) := by
  obtain ⟨q,hq⟩ : ∃ q, q = S.V.act (Real.sqrt 2 • v) := ⟨_,rfl⟩
  have hqh : q.IsHermitian := by rw [hq]; exact S.V.act_herm _
  have hqt : trace q = 0 := by rw [hq]; exact S.V.trace_act _
  obtain ⟨K,hK,C,hC,h⟩ := sample_rows hS D hc v hv
  obtain ⟨E₁,hE₁,ha⟩ := sample_arith hC hK
  obtain ⟨E,hE,hb⟩ := sample_crude hS D hc v hv
  obtain ⟨P,hP⟩ : ∃ P, P = probeWeight q ^ 2 / 2 := ⟨_,rfl⟩
  have hP₀ : 0 ≤ P := by rw [hP]; positivity
  have hQ := costConstant_one q
  refine ⟨2*E₁ + costConstant q + 4*C*(E+P),by positivity,?_⟩
  intro g X Y _ Ψ Q k H N ε R x t w hQ' hε hu hl hr s hs
  obtain rfl : q = Q := hq.trans hQ'.symm
  have hR₁ : 1 ≤ R := (show 1 ≤ 4/ε from (le_div_iff₀ hε).mpr (by linarith)).trans hl
  have hN₀ : 0 < N := by linarith
  have hT₀ : (0:ℝ) ≤ s.1 := Nat.cast_nonneg _
  have hρ₀ : 0 < R^15*N^(-(1:ℝ)/6) := mul_pos (by positivity) (Real.rpow_pos_of_pos hN₀ _)
  have hg := geometry_of_support w.l hs hε hu hl hr w.band
  by_cases hcase : C*s.1 ≤ N*ε/4
  · have hup : ∀ i, sampleMarks w.a s i ≤ d := fun i => w.upper _
    have h8 : 8 ≤ N*ε := by
      have := (div_le_iff₀ hε).mp hl
      nlinarith
    obtain ⟨j,hj₁,hj₂,hj₃⟩ := exists_exponent (N := N) (by linarith)
    have h₁ := h g X w hε h8 s hs hcase hj₁ hup
    have h₂ := sample_trace hS w.A w.B w.P w.a w.l q (s := s) hup (fun i => w.lower _)
      (fun i => w.matched _ (matched_off_excluded hs i)) hg hqh hqt
    rw [← hq] at h₁
    generalize traceCost (blockUnitary (registerGates hS hup (sampleMarks w.l s) N)
      (positiveList w.A w.P s) (negativeList w.A w.P s))
      (exteriorCharge hup (sampleMarks w.l s) N q (positiveList w.A w.P s))
      (exteriorCharge hup (sampleMarks w.l s) N q (negativeList w.A w.P s)) = Z at h₁ h₂
    have h₃ := ha hε hl hr hR₁ hT₀ hj₂ hj₃
    have h₅ : |Z/N^2 - classicalSample w.B w.P w.a w.l q s| ≤
        costConstant q*(1+(s.1:ℝ))^14*(R^15*N^(-(1:ℝ)/6)) := h₂.trans_eq (by ring)
    refine (good_arith hE₁.le hN₀ hε hu hρ₀.le hT₀ h₁ h₃ h₅).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hρ₀.le
    exact le_add_of_nonneg_right (by positivity)
  · push Not at hcase
    have h₄ := classicalSample_size (A := w.B) (S := w.P) (height := w.a) (label := w.l) (q := q) s
      hP.ge (fun i => w.small _)
    have h₃ := hb g X w hN₀ s
    have h₅ : 0 ≤ ‖sampleSpin X w s‖^2/2/N^2 := by positivity
    have h₇ : |‖sampleSpin X w s‖^2/2/N^2 - classicalSample w.B w.P w.a w.l q s| ≤
        (E+P)*(1+(s.1:ℝ))^2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h₅]
      linarith
    refine (crude_arith hC (by positivity) hT₀ hε hl hR₁ hr hcase h₇).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hρ₀.le
    exact le_add_of_nonneg_left (by positivity)

end Marks
end Kpz.ThermalPressure.Kernel
