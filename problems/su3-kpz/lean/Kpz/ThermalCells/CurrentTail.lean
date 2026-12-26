import Kpz.ThermalCells.RingError
import Kpz.ThermalTransport.Moderate

/-!
# The first spatial moment of a two-time correlation

Outside a cone the correlation of two local bond observables decays
exponentially in the distance, so that its first spatial moment is bounded by
a power of the time.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting Kpz.Singlet
open Kpz.Rows Kpz.ThermalState Kpz.ThermalTransport
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

variable {d : ℕ} [NeZero d] {h : Two d} {hh : hᴴ = h} {β : ℝ}

namespace Comparison

variable (D : Comparison hh β) (G : GibbsLimit (openBond hh) β)

include D in
/-- The first spatial moment of the correlation of two bond observables grows at most as the square of
the time. -/
theorem moderate (X Y : Two d) (hx : Xᴴ = X) :
    G.equilibrium.Moderate (G.form.embed (bondDensity X)) (G.form.embed (bondDensity Y)) := by
  obtain ⟨N,hN⟩ : ∃ N : ℝ, N = ‖G.form.embed (bondDensity X)‖*‖G.form.embed (bondDensity Y)‖ :=
    ⟨_,rfl⟩
  have hN₀ : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨S,hS⟩ : ∃ S : ℝ, S = speedFor D.K := ⟨_,rfl⟩
  have hS₀ : 0 < S := by rw [hS]; exact speedFor_pos D.pos
  have hr := D.rate_positive
  have hr₁ := D.rate_lt
  have hg : Summable fun x : ℤ => (1+|(x:ℝ)|) * D.rate^x.natAbs := by
    have hn : Summable fun n : ℕ => (1+(n:ℝ))*D.rate^n := by
      have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
        (r := D.rate) (by rwa [Real.norm_of_nonneg hr.le])
      have h₂ := summable_geometric_of_lt_one hr.le hr₁
      refine (h₂.add h₁).congr fun n => ?_
      rw [pow_one]; ring
    refine Summable.of_nat_of_neg ?_ ?_
    · exact hn.congr fun n => by simp
    · exact hn.congr fun n => by simp
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M = ∑' x : ℤ, (1+|(x:ℝ)|) * D.rate^x.natAbs := ⟨_,rfl⟩
  have hM₀ : 0 ≤ M := by rw [hM]; exact tsum_nonneg fun x => by positivity
  have hO := D.outside_nonneg X Y
  have hsum (s : ℝ) := G.equilibrium.summable_weighted (G.embed_local (bondDensity X))
    (G.embed_local (bondDensity Y)) s
  refine ⟨N*(200*(S+1))^2*6 + D.outsideCost X Y*M,by positivity,fun s hs => ?_⟩
  have h₁ : Summable fun x : ℤ => (1+|(x:ℝ)|) *
      ‖⟪G.form.embed (bondDensity X),G.equilibrium.T x
        (G.equilibrium.U s (G.form.embed (bondDensity Y)))⟫_ℂ‖ := by
    refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_) ((hsum s).mul_left 2)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (|(x:ℝ)|-1),sq_abs (x:ℝ)]
  refine ⟨h₁,?_⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n = 64*(⌈S*s⌉₊+1) := ⟨_,rfl⟩
  have hn₁ : 64 ≤ n := by omega
  have hn₂ : n/64 = ⌈S*s⌉₊+1 := by omega
  have hv : speedFor D.K*s ≤ (n/64:ℕ) := by
    rw [hn₂,← hS]; push_cast; linarith [Nat.le_ceil (S*s)]
  have hnn : (n:ℝ) ≤ 128*(S+1)*(1+s) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ S*s)).le
    rw [hn]; push_cast; nlinarith
  have hbound (x : ℤ) : (1+|(x:ℝ)|) * ‖⟪G.form.embed (bondDensity X),G.equilibrium.T x
      (G.equilibrium.U s (G.form.embed (bondDensity Y)))⟫_ℂ‖ ≤
      (if x ∈ Finset.Icc (-(n:ℤ)) n then (1+(n:ℝ))*N else 0) +
        D.outsideCost X Y*((1+|(x:ℝ)|) * D.rate^x.natAbs) := by
    have hp : 0 ≤ D.outsideCost X Y*((1+|(x:ℝ)|) * D.rate^x.natAbs) := by positivity
    split_ifs with hx'
    · refine le_add_of_le_of_nonneg ?_ hp
      have h₂ : |(x:ℝ)| ≤ n := by
        rw [abs_le]; rw [Finset.mem_Icc] at hx'
        exact ⟨by exact_mod_cast hx'.1,by exact_mod_cast hx'.2⟩
      refine mul_le_mul (by linarith) ?_ (norm_nonneg _) (by positivity)
      refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [LinearIsometry.norm_map,G.equilibrium.group.norm_map,hN]
    · rw [zero_add,mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ho : x ∉ univ.map (separation n) := by
        intro hm
        obtain ⟨k,-,hk⟩ := mem_map.mp hm
        apply hx'
        rw [Finset.mem_Icc]
        change (if 2*k.val < n then (k.val:ℤ) else (k.val:ℤ) - n) = x at hk
        have := k.isLt
        split_ifs at hk <;> omega
      refine (D.bound_omitted G X Y hx hn₁ ho hs hv).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_of_le_one_right hO (pow_le_one₀ D.rate_pos.le D.upper.le)
  have hfin : Summable fun x : ℤ => if x ∈ Finset.Icc (-(n:ℤ)) n then (1+(n:ℝ))*N else 0 :=
    summable_of_ne_finset_zero (s := Finset.Icc (-(n:ℤ)) n) fun x hx' => ite_eq_right hx'
  refine (h₁.tsum_le_tsum hbound (hfin.add (hg.mul_left _))).trans ?_
  rw [hfin.tsum_add (hg.mul_left _),tsum_mul_left,← hM,
    tsum_eq_sum (s := Finset.Icc (-(n:ℤ)) n) fun x hx' => ite_eq_right hx',
    Finset.sum_congr rfl fun x hx' => ite_eq_left hx',Finset.sum_const,Int.card_Icc,nsmul_eq_mul]
  have h₃ : (((n:ℤ)+1-(-(n:ℤ))).toNat:ℝ) = 2*n+1 := by
    rw [show ((n:ℤ)+1-(-(n:ℤ))).toNat = 2*n+1 by omega]; push_cast; ring
  rw [h₃,add_mul (N*(200*(S+1))^2*6)]
  have h₄ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₅ : 1 ≤ (1+s)^2 := by nlinarith
  refine add_le_add ?_ (le_mul_of_one_le_right (mul_nonneg hO hM₀) h₅)
  calc (2*(n:ℝ)+1)*((1+n)*N) ≤ (3*n)*((2*n)*N) := by gcongr <;> linarith
    _ = 6*N*(n:ℝ)^2 := by ring
    _ ≤ 6*N*(128*(S+1)*(1+s))^2 := by gcongr
    _ ≤ 6*N*(200*(S+1)*(1+s))^2 := by gcongr; norm_num
    _ = _ := by ring

include D in
theorem tempered (X : Two d) (hx : Xᴴ = X) :
    ∃ C : ℝ, 0 ≤ C ∧ G.equilibrium.Tempered (G.form.embed (bondDensity X)) C 2 :=
  (D.moderate G X X hx).tempered

end Comparison
end Kpz.Yangian.Periodic
