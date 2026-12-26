import Kpz.ThermalOrder.FastGrowth
import Kpz.ThermalOrder.EndPowers
import Kpz.ThermalState.MarkCurrent

/-!
# Superdiffusion for rational bonds

A rational bond changes the ordered pair of two neighbouring spins into the difference of the two spins. The sum of all ordered pairs on an open chain is then conserved up to one spin at each end, without a
local correction. The correlation of the end spin with the total spin never vanishes, so transport is superdiffusive at every temperature.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalCurrent
open Kpz.Yangian (One Two Invariant Test ad_apply)
open Kpz.Rows (padL_loc)
open Kpz.ThermalState.Block (current_at_center)
open scoped Topology

variable {d N : ℕ} [NeZero d] {η : Bond d} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d} {σ : ℝ}

/-- The coefficients of the ordered pairs in the direction `v`. -/
def direction (𝔤 : LieAlg N) (v : Fin N → ℝ) (p : Fin N × Fin N) : ℝ := ∑ b, v b*𝔤.f b p.1 p.2

theorem direction_single (a : Fin N) : direction 𝔤 (Pi.single a 1) = fun p => 𝔤.f a p.1 p.2 := by
  funext p
  rw [direction,sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb,zero_mul]) (fun h => (h (mem_univ a)).elim),Pi.single_eq_same,one_mul]

/-- A sum over the ordered pairs of sites. -/
theorem sum_pairs {M : Type*} [AddCommMonoid M] (n : ℕ) (F : Fin n → Fin n → M) (g : ℕ → ℕ → M) (h : ∀ x y : Fin n, g x y = F x y) : ∑ y : Fin n, ∑ x ∈ Iio y, F x y = ∑ x ∈ Ico 0 n, ∑ y ∈ Ico (x+1) n, g x y := by
  have h₁ (y : Fin n) : ∑ x ∈ Iio y, F x y = ∑ x : Fin n, if x < y then F x y else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext x; simp) fun _ _ => rfl
  have h₂ (x : ℕ) (hx : x ∈ Ico 0 n) : ∑ y ∈ Ico (x+1) n, g x y = ∑ y ∈ range n, if x < y then g x y else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [mem_Ico,mem_filter,mem_range]
    omega
  simp_rw [h₁]
  rw [sum_comm,sum_congr rfl h₂,← range_eq_Ico,← Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ range n, if x < y then g x y else 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun y => if (x:ℕ) < y then g x y else 0)]
  exact sum_congr rfl fun y _ => by rw [h]; rfl

/-- The nested commutator with the coupling is a sum of ordered pairs of spins. -/
theorem ordered_direction (V : Rep 𝔤 (Fin d)) (v : Fin N → ℝ) (n : ℕ) : ordered V.T (direction 𝔤 v) (0:Obs d 1) n = Kpz.Yangian.ordered V (V.act v) (n+1) := by
  have h₀ (x : ℤ) : placeAt (0:Obs d 1) n x = 0 := by
    unfold placeAt
    split
    · exact map_zero _
    · rfl
  have had (a : Fin N) : adM (V.T a) (V.act v) = Complex.I•∑ e, ((∑ b, v b*𝔤.f b e a:ℝ):ℂ)•V.T e := by
    rw [ad_apply,Rep.act,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
    simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,V.comm,Complex.ofReal_sum,Finset.sum_smul]
    rw [sum_comm,Finset.smul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [smul_comm,Finset.smul_sum]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    rw [smul_smul,← 𝔤.f_cyc a b e,Complex.ofReal_mul]
  unfold Kpz.Yangian.ordered ordered first
  simp only [h₀,zero_add]
  rw [sum_comm]
  have h₁ (a : Fin N) (y : Fin (n+1)) : (∑ x ∈ Iio y, loc x (adM (V.T a) (V.act v)))*loc y (V.T a) = Complex.I•∑ e, ((direction 𝔤 v (e,a):ℝ):ℂ)•∑ x ∈ Iio y, loc x (V.T e)*loc y (V.T a) := by
    simp only [had,loc_smul,loc_sum,direction]
    rw [← Finset.smul_sum,sum_comm,Matrix.smul_mul,Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    rw [← Finset.smul_sum,Matrix.smul_mul,Finset.sum_mul]
  simp_rw [h₁,← Finset.smul_sum]
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← Finset.smul_sum,sum_pairs (n+1) (fun x y => loc x (V.T e)*loc y (V.T a)) (fun x y => spinAt (V.T e) n x*spinAt (V.T a) n y) fun x y => by rw [spinAt_loc,spinAt_loc]]
  congr 1
  exact sum_congr rfl fun x _ => by rw [Finset.mul_sum]

theorem place_first (q : One d) (n : ℕ) : placeAt (loc (0:Fin 1) q) n 0 = loc 0 q := by
  rw [placeAt,ite_eq_left (by omega)]
  exact padL_loc (by omega) 0 _ _ (by simp) q

theorem place_last (q : One d) (n : ℕ) : placeAt (loc (0:Fin 1) q) n (n+1-(1:ℕ)) = loc (Fin.last n) q := by
  rw [placeAt,ite_eq_left (by omega)]
  exact padL_loc (by omega) 0 _ _ (by simp) q

/-- **A rational bond conserves the ordered pairs up to one spin at each end.** -/
theorem rational_ends (he : η.h = toCfg k) (hi : Invariant V k) {y : Fin N → ℝ} (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (v : Fin N → ℝ) :
    EndConserved η V.T (direction 𝔤 v) (0:Obs d 1) ((σ:ℂ)•loc 0 (V.act v)) (-((σ:ℂ)•loc 0 (V.act v))) 0 where
  skew p := by
    simp only [direction,Prod.fst_swap,Prod.snd_swap]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun b _ => by rw [𝔤.f_anti23 b p.2 p.1]; ring
  ends n _ := by
    rw [ordered_direction]
    refine (ht.all_intervals he hi hy v n).trans ?_
    have h₁ (z : ℂ) (X : Obs d 1) (x : ℤ) : placeAt (z•X) n x = z•placeAt X n x := by
      unfold placeAt
      split
      · exact map_smul _ _ _
      · rw [smul_zero]
    rw [← neg_smul,h₁,h₁,place_first,place_last,smul_sub,neg_smul,sub_eq_add_neg]

/-- The end response of a rational bond does not vanish at any temperature. -/
theorem rational_response (he : η.h = toCfg k) (hi : Invariant V k) {y : Fin N → ℝ} (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0) {v : Fin N → ℝ} (hv : V.act v ≠ 0) (β : ℝ) :
    edgeResponse η β (atLeft ((σ:ℂ)•loc (0:Fin 1) (V.act v))) (V.act v) ≠ 0 := by
  classical
  have hc := invariant_conserves he hi v
  have h₁ := (rational_ends he hi hy ht v).response (spin_charges he hi β) hc (zeroSpin_act he hi v β)
  obtain ⟨a,-,ha,h₂⟩ := free_overlap_nonzero he hi hy ht hσ hv β
  have h₃ := (Complex.continuous_re.tendsto _).comp h₂
  have h₄ := h₁.comp (tendsto_add_atTop_nat 1)
  have e : edgeResponse η β (atLeft ((σ:ℂ)•loc (0:Fin 1) (V.act v))) (V.act v) = a := by
    refine tendsto_nhds_unique (h₄.congr fun n => ?_) h₃
    have h₅ : placeAt (η.jcur2 (V.act v)) (2*(n+1)) (n+1:ℕ) = chainJ η (V.act v) n := by
      rw [← current_at_center hc,placeAt,ite_eq_left (by omega)]
      rfl
    change (gibbs (fieldEnergy η β 0 (2*(n+1))) 1 (placeAt (η.jcur2 (V.act v)) (2*(n+1)) (n+1:ℕ)*ordered V.T (direction 𝔤 v) (0:Obs d 1) (2*(n+1)))).re = _
    rw [ordered_direction,h₅,fieldEnergy_zero,gibbs_scale]
    rfl
  rw [e]
  exact ha

/-- **Superdiffusion of the spins for every rational bond, at every temperature.** The bond is any invariant two-site interaction that satisfies the rational equation in one direction. The transport is
faster than diffusive with the explicit powers in `FastGrowth`, and it is slower than ballistic by a power. -/
theorem rational_bond (he : η.h = toCfg k) (hi : Invariant V k) {y : Fin N → ℝ} (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0) (hV : ∃ v, V.act v ≠ 0) (β : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin N → ℝ, V.act v ≠ 0 → Superdiffusive η β 0 (V.act v) ∧ FastGrowth η β 0 (V.act v) ∧ BetweenPowers η β 0 δ (V.act v) := by
  classical
  have hends (a : Fin N) : ∃ (w m : ℕ) (Z L R : Obs d w), EndConserved η V.T (fun p => 𝔤.f a p.1 p.2) Z L R m :=
    ⟨1,0,_,_,_,direction_single a ▸ rational_ends he hi hy ht (Pi.single a 1)⟩
  obtain ⟨δ,hδ,h⟩ := spin_powers he hi hends hV β
  refine ⟨δ,hδ,fun v hv => ?_⟩
  have hc := rational_ends he hi hy ht v
  have hℓ := rational_response he hi hy ht hσ hv
  exact ⟨(spin_superdiffusion he hi hends hv hc (hℓ 0)).1 β (hℓ β),(spin_fast he hi hv hc).1 β (hℓ β),(h v hv).2 _ _ _ _ _ _ hc (hℓ β)⟩

end Kpz.ThermalOrder
