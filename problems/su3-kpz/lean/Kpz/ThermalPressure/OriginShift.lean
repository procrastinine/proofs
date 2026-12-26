import Kpz.ThermalPressure.OriginLaw

/-!
# The row at zero rapidity is the shift by one site

The gate of a register of the same shape as the site exchanges the register and the site at zero
rapidity. Its sweep therefore moves an operator on one site to the preceding site. The thermal
state is built on cells of several sites, whose translations move by whole cells, so this row
provides the translation by a single site.
-/

noncomputable section

open Matrix Filter Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.LaxFamily Kpz.Setting
open Kpz.ThermalTransport Kpz.ThermalState
open Kpz.Yangian Kpz.Yangian.Cells
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.Origin

section Site

variable {d r : ℕ}

lemma exchange_site_conj {G : Kpz.Rows.Gate (Fin d) d} (hG : G.R = swapM) (k : Fin r)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (G.Rg k)ᴴ * siteHom (Fin d) (Cfg d r) (loc k A) * G.Rg k = auxHom (Fin d) (Cfg d r) A := by
  have hu := (G.Rg_unitary k).1
  rw [← exchange_aux hG]
  simp only [Matrix.mul_assoc]
  rw [hu,Matrix.mul_one,← Matrix.mul_assoc,hu,Matrix.one_mul]

lemma exchange_aux_conj {G : Kpz.Rows.Gate (Fin d) d} (hG : G.R = swapM) (k : Fin r)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (G.Rg k)ᴴ * auxHom (Fin d) (Cfg d r) A * G.Rg k = siteHom (Fin d) (Cfg d r) (loc k A) := by
  have hu := (G.Rg_unitary k).1
  rw [← exchange_site hG]
  simp only [Matrix.mul_assoc]
  rw [hu,Matrix.mul_one,← Matrix.mul_assoc,hu,Matrix.one_mul]

lemma conj_steps {ι : Type} [Fintype ι] [DecidableEq ι] {T g h B S X S' : Matrix ι ι ℂ}
    (h₁ : Tᴴ * S * T = S) (h₂ : gᴴ * S * g = X) (h₃ : hᴴ * X * h = S') (h₄ : Bᴴ * S' * B = S') :
    (T * (g * (h * B)))ᴴ * S * (T * (g * (h * B))) = S' := by
  calc _ = Bᴴ * (hᴴ * (gᴴ * (Tᴴ * S * T) * g) * h) * B := by
        simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [h₁,h₂,h₃,h₄]

lemma other_gates (G : Kpz.Rows.Gate (Fin d) d) {a : Fin r} (A : Matrix (Fin d) (Fin d) ℂ)
    {p n : ℕ} (h : ∀ k : Fin r, p ≤ k.val → k.val < p + n → a ≠ k) :
    (Gate'.seg G p n)ᴴ * siteHom (Fin d) (Cfg d r) (loc a A) * Gate'.seg G p n =
      siteHom (Fin d) (Cfg d r) (loc a A) :=
  conj_of_commute (Gate'.seg_commute G n fun k hk hk' =>
    commute_siteHom_thA (fun _ _ => loc_comm (h k hk hk') _ _) _) (Gate'.seg_unitary G _ _).1

lemma sweep_factors (G : Kpz.Rows.Gate (Fin d) d) {j : ℕ} (hj : j + 1 < r) :
    G.Ug = Gate'.seg G (j+2) (r-(j+2)) (r := r) * (G.Rg ⟨j+1,hj⟩ *
      (G.Rg ⟨j,by omega⟩ * Gate'.seg G 0 j)) := by
  have h₁ := Gate'.Uk_seg G (r := r) (j+2) (r-(j+2))
  have h₂ := Gate'.Uk_seg G (r := r) 0 j
  rw [show j+2+(r-(j+2)) = r by omega,Gate.Uk_eq_Ug] at h₁
  rw [zero_add,Gate.Uk,Matrix.mul_one] at h₂
  rw [h₁,← h₂,← G.Uk_succ (show j < r by omega),← G.Uk_succ hj]

/-- **The sweep by an exchange moves an operator on one site to the preceding site.** -/
theorem sweep_site [NeZero d] {G : Kpz.Rows.Gate (Fin d) d} (hG : G.R = swapM) {j : ℕ} (hj : j + 1 < r)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    G.TcU (loc (⟨j+1,hj⟩ : Fin r) A) = loc ⟨j,by omega⟩ A := by
  rw [Gate.TcU,sweep_factors _ hj]
  refine (congrArg ptrA (conj_steps (other_gates _ A fun k hk _ h => ?_)
    (exchange_site_conj hG _ A) (exchange_aux_conj hG _ A) (other_gates _ A fun k _ hk h => ?_))).trans
      (Kpz.Rows.Gate.ptrA_siteHomG _)
  · have := congrArg Fin.val h
    simp only at this
    omega
  · have := congrArg Fin.val h
    simp only at this
    omega

end Site

section Cells

variable {d m : ℕ} [NeZero d] [NeZero m]

/-- The operator `A` on the single site `x` of the chain of cells of `m` sites. -/
def siteVector (A : One d) (x : ℤ) : Loc (d^m) :=
  ⟨qv (inside (⟨(x % (m:ℤ)).toNat,by
    have hm : (0:ℤ) < m := by exact_mod_cast NeZero.pos m
    have := Int.emod_nonneg x hm.ne'
    have := Int.emod_lt_of_pos x hm
    omega⟩ : Fin m) A) (x / (m:ℤ)),mem_Loc_of_mem (qv_mem _)⟩

lemma emb_site {L : ℕ} (b : ℤ) (k : Fin (m*L)) (A : One d) :
    emb b L (cellMap d m L (loc k A)) = (siteVector (m := m) A ((k.val:ℤ) + m*b) : Hs (d^m)) := by
  obtain ⟨⟨j,a⟩,rfl⟩ := (index m L).surjective k
  have hm : (0:ℤ) < m := by exact_mod_cast NeZero.pos m
  have ha : ((a.val:ℕ):ℤ) < m := by exact_mod_cast a.isLt
  have hx : (((index m L (j,a)).val : ℕ):ℤ) + m*b = a.val + m*(b+j.val) := by
    rw [index_val]; push_cast; ring
  have h1 : (((index m L (j,a)).val : ℕ):ℤ) + m*b = a.val + m*(b+j.val) := hx
  have hq : ((((index m L (j,a)).val : ℕ):ℤ) + m*b) / (m:ℤ) = b + j.val := by
    rw [hx,Int.add_mul_ediv_left _ _ hm.ne',Int.ediv_eq_zero_of_lt (by omega) ha,zero_add]
  have hr : ((((index m L (j,a)).val : ℕ):ℤ) + m*b) % (m:ℤ) = a.val := by
    rw [hx,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) ha]
  rw [cellMap_loc,emb_loc]
  change _ = qv (inside _ A) _
  rw [hq]
  congr 2
  exact Fin.ext (by simp only [hr,Int.toNat_natCast])

variable {α : Type} [Fintype α] [DecidableEq α] (G : ℝ → Gate α d)
  {P : ℝ → Gate (Fin d) d}

/-- The sweep at zero rapidity moves an operator on the site `x` to the site `x - 1`. -/
lemma sweep_siteVector
    (hG : ∀ u {r : ℕ} (Y : ChainOp d r), (G u).TcU Y = (P u).TcU Y) (hP : (P 0).R = swapM)
    (A : One d) (x : ℤ) : ∀ᶠ N in atTop,
      finiteSweep (cellGate (G 0) m) (siteVector A x) N = siteVector A (x-1) := by
  filter_upwards [eventually_ge_atTop (x.natAbs+2)] with N hN
  have hm : 1 ≤ m := NeZero.one_le
  have hmN : N ≤ m*N := Nat.le_mul_of_pos_left N hm
  have hmN' : m*(2*N+1) = m*N + m*N + m := by ring
  obtain ⟨j,hj⟩ : ∃ j : ℕ, ((j+2:ℕ):ℤ) = x + (m*N:ℕ) := ⟨(x + (m*N:ℕ) - 2).toNat,by omega⟩
  have hjr : j + 2 < m*(2*N+1) := by omega
  have hbox : boxSites (siteVector (m := m) A x) N = loc ⟨j+2,hjr⟩ A := by
    have e : (siteVector (m := m) A x : Hs (d^m)) =
        emb (-(N:ℤ)) (2*N+1) (cellMap d m (2*N+1) (loc ⟨j+2,hjr⟩ A)) := by
      rw [emb_site]
      congr 2
      push_cast at hj ⊢
      linarith
    rw [boxSites,e,toMat_emb,AlgEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [sweep_cells G hG,hbox,sweep_site hP hjr,emb_site]
  congr 2
  push_cast at hj ⊢
  linarith

/-- Translation by one cell moves an operator by `m` sites. -/
lemma translate_siteVector (A : One d) (x n : ℤ) :
    translate n (siteVector (m := m) A x) = siteVector A (x + m*n) := by
  have hm : (0:ℤ) < m := by exact_mod_cast NeZero.pos m
  apply Subtype.ext
  change Sh n (qv (inside _ A) (x / (m:ℤ))) = qv (inside _ A) ((x + m*n) / (m:ℤ))
  rw [Sh_qv,Int.add_mul_ediv_left _ _ hm.ne']
  congr 2
  exact Fin.ext (by simp only [Int.add_mul_emod_self_left])

/-- The charge of the cell at the origin is the sum of the charges of its sites. -/
lemma cell_siteVector (q : One d) :
    spinDensity (cellSpin q m) = ∑ a : Fin m, siteVector (m := m) q (a.val:ℤ) := by
  have hm : (0:ℤ) < m := by exact_mod_cast NeZero.pos m
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change qv (cellSpin q m) 0 = ∑ a : Fin m, qv (inside _ q) ((a.val:ℤ) / (m:ℤ))
  rw [cellSpin_sum]
  have hl : ∀ B : One (d^m), qv B 0 = embL 0 1 (Kpz.CurrentBound.locAlg 0 B) := fun _ => rfl
  rw [hl,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : ((a.val:ℕ):ℤ) < m := by exact_mod_cast a.isLt
  rw [← hl,Int.ediv_eq_zero_of_lt (by omega) ha]
  congr 2
  exact Fin.ext (by simp only [Int.emod_eq_of_lt (show (0:ℤ) ≤ a.val by omega) ha,
    Int.toNat_natCast])

variable {η : Bond (d^m)} {β : ℝ} (g : GibbsLimit η β)

/-- Repeated application of a one-site shift. -/
lemma shift_pow {T : g.form.H →L[ℂ] g.form.H} {A : One d}
    (hT : ∀ x, T (g.form.embed (siteVector (m := m) A x)) = g.form.embed (siteVector (m := m) A (x-1)))
    (x : ℤ) (k : ℕ) :
    (T ^ k) (g.form.embed (siteVector (m := m) A x)) = g.form.embed (siteVector (m := m) A (x-k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change T ((T ^ k) _) = _
    rw [ih,hT]
    exact congrArg (fun y : ℤ => g.form.embed (siteVector (m := m) A y)) (by push_cast; ring)

/-- As many one-site shifts as there are sites in a cell translate the cell charge by one
cell. -/
lemma shift_cell {T : g.form.H →L[ℂ] g.form.H} {q : One d}
    (hT : ∀ x, T (g.form.embed (siteVector (m := m) q x)) = g.form.embed (siteVector (m := m) q (x-1))) :
    (T ^ m) (g.form.embed (spinDensity (cellSpin q m))) =
      g.form.T (-1) (g.form.embed (spinDensity (cellSpin q m))) := by
  rw [cell_siteVector,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [shift_pow g hT,InvariantForm.T_embed,translate_siteVector]
  exact congrArg (fun y : ℤ => g.form.embed (siteVector (m := m) q y)) (by ring)

end Cells

end Kpz.ThermalPressure.Origin

namespace Kpz.ThermalPressure.Kernel

open Origin MeasureTheory
open Kpz.ThermalHierarchy Kpz.ThermalDefect Kpz.ThermalDefect.Slots.Rectangular
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter

section Shift

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Kpz.Yangian.Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ}

/-- **The row at zero rapidity of the shape of the site is the shift by one site.** It takes the
vector of an operator on the site `x` to the vector of the same operator on the site `x - 1`,
for every flow. -/
theorem row_shift (X : Rows hS D R hc g v)
    (A : One p) (x : ℤ) :
    (X.cut site 0).T (g.form.embed (siteVector (m := m) A x)) =
      g.form.embed (siteVector (m := m) A (x-1)) := by
  refine tendsto_nhds_unique ((X.realizes site 0).action _)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [sweep_siteVector (m := m)
    (fun u => rowGate (rectangleRow hS (i := site) D (R site)) u)
    (fun u _ Y => row_sweep hS D (R site) u Y) (square D hS (rank_bound site)).regular A x] with N hN
  exact congrArg g.form.embed hN.symm

/-- As many shifts by one site as there are sites in a cell translate the cell charge by one
cell. -/
theorem row_shift_cell (X : Rows hS D R hc g v) :
    ((X.cut site 0).T ^ m)
        (cellCharge hS D hc g v) =
      g.form.T (-1) (cellCharge hS D hc g v) := by
  exact shift_cell g (row_shift hS D X _)

end Shift

section Momentum

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Kpz.Yangian.Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

open Joint Joint.RowFamily in
/-- **The value of the phase at zero rapidity.** The multiplier of the row of the shape of the
site at zero rapidity is the one-site translation, so its `m`-th power is the inverse translation by one
cell of `m` sites, almost everywhere in the spectral law of the cell charge. -/
theorem site_momentum (X : Rows hS D R hc g v)
    (hv : v ≠ 0) (A : Model g.equilibrium (X.family hv).operators ρ)
    (Dt : Transform ρ (cellCharge hS D hc g v)) :
    ∀ᵐ x ∂cyclicLaw ρ (cellCharge hS D hc g v),
      (extend A Dt site).F x 0 ^ m = A.space (-1) x := by
  have h : Cut.orbit ρ (cellCharge hS D hc g v)
      (A.row (site,0) ^ m) = Cut.orbit ρ _ (A.space (-1)) := by
    apply Subtype.ext
    change ρ (A.row (site,0) ^ m) _ = ρ (A.space (-1)) _
    rw [map_pow,A.action,A.shift]
    exact row_shift_cell hS D X
  filter_upwards [Dt.formula (A.row (site,0) ^ m),
    Dt.formula (A.space (-1)),(extend A Dt site).real 0] with x h1 h2 h3
  rw [Complex.ofReal_zero] at h3
  rw [h3,← h2,← h,h1]
  rfl

end Momentum

end Kpz.ThermalPressure.Kernel
