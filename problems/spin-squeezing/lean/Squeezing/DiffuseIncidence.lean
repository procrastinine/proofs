module

public import Squeezing.DiffuseGradient
public import Squeezing.SpectrumLocal

@[expose] public section

/-!
# How the total sensitivity to local operators can grow
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {s : Finset (Fin N)} {i : Fin N} {B : Op N} {D E : Single} {k : ℕ}

def total (A : Op N) := ∑ i, grad i A

def twice (A : Op N) := ∑ i, (total (ad (localOp X i) A) + total (ad (localOp Z i) A))

def size (A : Op N) := total A + twice A

theorem total_pos (A : Op N) : 0 ≤ total A :=
  Finset.sum_nonneg fun i _ => grad_nonneg i A

theorem twice_pos (A : Op N) : 0 ≤ twice A :=
  Finset.sum_nonneg fun _ _ => add_nonneg (total_pos _) (total_pos _)

theorem size_pos (A : Op N) : 0 ≤ size A := add_nonneg (total_pos _) (twice_pos _)

theorem ad_local (hb : Supported s B) (D : Single) (i : Fin N) :
    Supported s (ad (localOp D i) B) := by
  by_cases h : i ∈ s
  · exact ((Supported.site D h).mul hb).sub (hb.mul (.site D h))
  have hz := hb.disjoint (Supported.site D (Finset.mem_singleton_self i))
    (by simp [h])
  rw [ad_eq,hz.eq,sub_self]
  exact .zero

theorem ad_outside (hb : Supported s B) (D : Single) (hi : i ∉ s) :
    ad (localOp D i) B = 0 := by
  have hz := hb.disjoint (Supported.site D (Finset.mem_singleton_self i))
    (by simp [hi])
  rw [ad_eq,hz.eq,sub_self]

theorem ad_shrink (h : Axis D) (i : Fin N) (B : Op N) :
    ‖ad (localOp D i) B‖ ≤ 2*‖B‖ := by
  refine (bound_ad _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (h.norm i) (norm_nonneg B)]

theorem ad_zero (A : Op N) : ad 0 A = 0 := by rw [ad_eq,zero_mul,mul_zero,sub_self]

theorem supported_sum {f : Fin N → ℝ} {c : ℝ} (hk : s.card ≤ k) (hc : 0 ≤ c)
    (h : ∀ i, f i ≤ c) (hz : ∀ i ∉ s, f i = 0) :
    ∑ i, f i ≤ k*c := by
  rw [←Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hz _ hi)]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ s) => h i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hc

theorem first_sum (hb : Supported s B) (hk : s.card ≤ k) (hd : Axis D) (A : Op N) :
    ∑ i, ‖ad (ad (localOp D i) B) A‖ ≤
       (4*k)*‖B‖*(∑ j ∈ s, grad j A) := by
  have hp : 0 ≤ ∑ j ∈ s, grad j A := Finset.sum_nonneg fun i _ => grad_nonneg i _
  rw [show (4*k:ℝ)*‖B‖*(∑ j ∈ s, grad j A) =
      k*(2*(2*‖B‖)*(∑ j ∈ s, grad j A)) by ring]
  apply supported_sum hk (by positivity)
  · intro i
    exact (local_comm (ad_local hb D i) A).trans (by
      gcongr;exact ad_shrink hd _ _)
  intro i hi
  rw [ad_outside hb _ hi,ad_zero,norm_zero]

theorem second_sum (hb : Supported s B) (hk : s.card ≤ k) (hd : Axis D) (he : Axis E)
    (A : Op N) :
    ∑ i, ∑ j, ‖ad (ad (localOp E j) (ad (localOp D i) B)) A‖ ≤
       (8*k^2:ℝ)*‖B‖*(∑ l ∈ s, grad l A) := by
  have hp : 0 ≤ ∑ j ∈ s, grad j A := Finset.sum_nonneg fun i _ => grad_nonneg i _
  rw [show (8*k^2:ℝ)*‖B‖*(∑ j ∈ s, grad j A) =
      k*(4*k*(2*‖B‖)*(∑ j ∈ s, grad j A)) by ring]
  apply supported_sum hk (by positivity)
  · intro i
    exact (first_sum (ad_local hb D i) hk he A).trans (by gcongr;exact ad_shrink hd _ _)
  intro i hi
  simp only [ad_outside hb _ hi,map_zero,ad_zero,norm_zero,Finset.sum_const_zero]

theorem incidence {ι : Type*} [Fintype ι] {S : ι → Finset (Fin N)} {w : ι → ℝ}
    {K : ℝ} (h : OnSite S w K) (A : Op N) :
    ∑ l, w l*(∑ j ∈ S l, grad j A) ≤ K*total A := by
  have ht (l : ι) : w l*(∑ j ∈ S l, grad j A) =
      ∑ j, (if j ∈ S l then w l else 0)*grad j A := by
    simp [ite_mul,Finset.mul_sum]
  simp only [ht]
  rw [Finset.sum_comm,total,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h j) (grad_nonneg j _)

end Squeezing.DiffuseSpin
