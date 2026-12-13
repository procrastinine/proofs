module

public import Squeezing.OATOrder

@[expose] public section


/-! # Thermal easy-plane order with arbitrary positive isotropic exchange

The exchange commutes with SU(2) and its multiplicity spaces have been
diagonalized. The resulting eigenvalue e_jλ is constant across m. It may vary
arbitrarily between multiplets, provided it is nonnegative and vanishes on the
fully symmetric multiplet. Appending -(κ/N)(Jx²+Jy²) gives an explicitly
weighted spectrum. No assumption on the exchange graph or spectral gap is
used. The microscopic identification with this representation is the usual
angular-momentum decomposition. -/
namespace Squeezing.HybridOrder
open OATOrder
noncomputable section

abbrev Rows (N : ℕ) := Fin (rows N).length
def planar {N : ℕ} (i : StateIndex N) : ℝ := moment (spinLabel i,i.2.val)
def energy {N : ℕ} (e : Rows N → ℝ) (κ : ℝ) (i : StateIndex N) : ℝ :=
  e i.1 - κ*planar i/N
def weight {N : ℕ} (e : Rows N → ℝ) (κ β : ℝ) (i : StateIndex N) : ℝ :=
  Real.exp (-β*energy e κ i)
def mean {τ : Type*} [Fintype τ] (w f : τ → ℝ) : ℝ :=
  (∑ i, w i*f i)/(∑ i, w i)
def gibbsEnergy (N : ℕ) (e : Rows N → ℝ) (κ β : ℝ) : ℝ :=
  mean (weight e κ β) (energy e κ)
def planarOrder (N : ℕ) (e : Rows N → ℝ) (κ β : ℝ) : ℝ :=
  mean (weight e κ β) (fun i => planar i/(N:ℝ)^2)

theorem dimension (N : ℕ) : Fintype.card (StateIndex N) = 2^N := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := congrArg (fun l : List ℕ => (l.map (·+1)).sum) (List.ofFn_getElem (xs := rows N))
  change (List.map (·+1) (List.ofFn (fun i : Fin (rows N).length => (rows N)[i]))).sum = _ at h
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,dim_rows] using! h

private theorem planar_cap {N : ℕ} (i : StateIndex N) :
    planar i ≤ (N:ℝ)*((N:ℝ)+2)/4 := by
  have hr : (spinLabel i:ℝ) ≤ N := by
    exact_mod_cast row_bound (List.getElem_mem (l := rows N) i.1.isLt)
  have h := mul_le_mul hr (show (spinLabel i:ℝ)+2 ≤ (N:ℝ)+2 by linarith)
    (by positivity) (by positivity)
  unfold planar moment
  nlinarith only [h,sq_nonneg ((i.2.val:ℝ)-(spinLabel i:ℝ)/2)]

private theorem top_witness (N : ℕ) :
    ∃ i : StateIndex N, spinLabel i = N ∧ (N:ℝ)^2/4 ≤ planar i := by
  obtain ⟨j,hj,hjN⟩ := List.mem_iff_getElem.mp (top_row N)
  let row : Rows N := ⟨j,hj⟩
  let k : Fin ((rows N)[row]+1) := ⟨N/2,by dsimp [row];rw [hjN];omega⟩
  refine ⟨⟨row,k⟩,hjN,?_⟩
  change (N:ℝ)^2/4 ≤ (moment ((rows N)[row],N/2))
  dsimp [row]
  rw [hjN]
  let m := N/2
  have hl : 2*m ≤ N := by dsimp [m];omega
  have hu : N ≤ 2*m+1 := by dsimp [m];omega
  have hl' : 2*(m:ℝ) ≤ N := by exact_mod_cast hl
  have hu' : (N:ℝ) ≤ 2*m+1 := by exact_mod_cast hu
  change (N:ℝ)^2/4 ≤ moment (N,m)
  unfold moment
  rcases Nat.eq_zero_or_pos N with h|h
  · subst N; norm_num [m]
  · have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr hl') (by linarith : 0 ≤ 1-((N:ℝ)-2*m))]

private theorem mean_mono {τ : Type*} [Fintype τ] (w f g : τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i≤g i) : mean w f ≤ mean w g := by
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg (fun i _ => hw i))
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))

/-- The analytic transversely ordered region is uniform over graph, strength,
range and multiplicity splitting of the positive exchange. -/
theorem ordered_energy (N : ℕ) (hN : 0<N) (e : Rows N → ℝ) (κ β : ℝ)
    (hκ : 0<κ) (hβ : 0<β) (he : ∀ r, 0≤e r) (htop : ∀ r, (rows N)[r]=N → e r=0) :
    1/4 - Real.log 2/(β*κ) ≤ planarOrder N e κ β ∧
    -κ*((N:ℝ)+2)/4 ≤ gibbsEnergy N e κ β ∧
    gibbsEnergy N e κ β ≤ -κ*N/4 + N*Real.log 2/β := by
  classical
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨j,hj,hq⟩ := top_witness N
  let : Nonempty (StateIndex N) := ⟨j⟩
  have hdim : Real.log (Fintype.card (StateIndex N):ℝ) = (N:ℝ)*Real.log 2 := by
    rw [dimension]; push_cast; rw [Real.log_pow]
  have hE : gibbsMean β (fun i => -(energy e κ i)) = -gibbsEnergy N e κ β := by
    simp only [gibbsMean,gibbsEnergy,mean,weight,mul_neg,neg_mul,Finset.sum_neg_distrib,neg_div]
  have htrial : energy e κ j ≤ -κ*N/4 := by
    rw [energy,htop _ hj,zero_sub]
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hκ.le) hn.le
    have hh : κ*((N:ℝ)^2/4)/N = κ*N/4 := by field_simp
    rw [hh] at h
    linarith
  have hEntropy := entropy_bound β (fun i => -(energy e κ i)) j
  rw [hdim,hE] at hEntropy
  have hup : gibbsEnergy N e κ β ≤ -κ*N/4 + N*Real.log 2/β := by
    apply (mul_le_mul_iff_of_pos_left hβ).mp
    have hcancel : β*(-κ*N/4+N*Real.log 2/β) = β*(-κ*N/4)+N*Real.log 2 := by field_simp
    rw [hcancel]
    nlinarith only [hEntropy,mul_le_mul_of_nonneg_left htrial hβ.le]
  have hpoint (i : StateIndex N) : -κ*((N:ℝ)+2)/4 ≤ energy e κ i := by
    unfold energy
    have h := mul_le_mul_of_nonneg_left (planar_cap i) hκ.le
    have h' := div_le_div_of_nonneg_right h hn.le
    have hh : κ*((N:ℝ)*(N+2)/4)/N = κ*(N+2)/4 := by field_simp
    rw [hh] at h'
    linarith only [h',he i.1]
  have hlo : -κ*((N:ℝ)+2)/4 ≤ gibbsEnergy N e κ β := by
    have h := expectation_le (weight e κ β) (fun i => -(energy e κ i)) (κ*((N:ℝ)+2)/4)
      (fun _ => Real.exp_pos _) (fun i => by linarith only [hpoint i])
    simpa only [gibbsEnergy,mean,mul_neg,neg_mul,Finset.sum_neg_distrib,neg_div,neg_le] using! h
  have hrel : (-κ*N)*planarOrder N e κ β ≤ gibbsEnergy N e κ β := by
    have h := mean_mono (weight e κ β) (fun i => (-κ*N)*(planar i/(N:ℝ)^2)) (energy e κ)
      (fun _ => (Real.exp_pos _).le) (fun i => by
        unfold energy
        have hh : (-κ*N)*(planar i/(N:ℝ)^2) = -(κ*planar i/N) := by field_simp
        simp only [hh]
        linarith only [he i.1])
    convert! h using 1
    dsimp only [planarOrder,mean]
    simp_rw [←mul_left_comm (-κ*(N:ℝ)),←Finset.mul_sum]
    ring
  refine ⟨?_,hlo,hup⟩
  apply (mul_le_mul_iff_of_pos_left (mul_pos hκ hn)).mp
  have hc : (κ*N)*(1/4-Real.log 2/(β*κ)) = κ*N/4-N*Real.log 2/β := by field_simp
  rw [hc]
  linarith only [hrel,hup]

def rowFactor {N : ℕ} (e : Rows N → ℝ) (κ β : ℝ) (i : Rows N) : ℝ :=
  let j := ((rows N)[i]:ℝ)/2
  Real.exp (-β*(e i - κ*j*(j+1)/N))

/-- The conditional law within a multiplet has exactly the same Gaussian
magnetic factor at all exchange energies and graph couplings. -/
theorem gibbs_weight_factor {N : ℕ} (e : Rows N → ℝ) (κ β : ℝ) (i : Rows N)
    (k : Fin ((rows N)[i]+1)) :
    weight e κ β ⟨i,k⟩ = rowFactor e κ β i *
      Real.exp (-(β*κ/N)*magSq (rows N)[i] k) := by
  unfold weight energy planar spinLabel moment magSq rowFactor
  rw [←Real.exp_add]
  congr 1
  ring

def axialOrder (N : ℕ) (e : Rows N → ℝ) (κ β : ℝ) : ℝ :=
  mean (weight e κ β) (fun i => magSq (spinLabel i) i.2) / (N:ℝ)^2

/-- Axial fluctuation density goes to zero, with the same finite-size bound
as the collective XY model itself. No restriction on the exchange offsets. -/
theorem axial_bound (N : ℕ) (hN : 0<N) (e : Rows N → ℝ) (κ β : ℝ)
    (hκ : 0<κ) (hβ : 0<β) :
    axialOrder N e κ β ≤ Real.log ((N:ℝ)+1)/(β*κ*N) + 1/(4*(N:ℝ)^2) := by
  classical
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let b : ℝ := β*κ/N
  have hb : 0<b := div_pos (mul_pos hβ hκ) hn
  let cap := (Real.log ((N:ℝ)+1)+b/4)/b
  have hrow (r : Rows N) :
      (∑ k : Fin ((rows N)[r]+1), weight e κ β ⟨r,k⟩ * magSq (rows N)[r] k) ≤
        cap * (∑ k : Fin ((rows N)[r]+1), weight e κ β ⟨r,k⟩) := by
    let l := (rows N)[r]
    let u (k : Fin (l+1)) := Real.exp (-b * magSq l k)
    have hu : 0 < ∑ k, u k := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hE : rowAxial l b = (∑ k, u k * magSq l k)/(∑ k, u k) := by
      simp [rowAxial,gibbsMean,u,mul_neg,neg_mul,Finset.sum_neg_distrib,neg_div]
    have hrl : (l:ℝ) ≤ N := by exact_mod_cast row_bound (List.getElem_mem (l:=rows N) r.isLt)
    have hx := row_axial_bound l b hb
    have hlog := Real.log_le_log (by positivity : 0<(l:ℝ)+1) (show (l:ℝ)+1 ≤ N+1 by linarith)
    have hcap : rowAxial l b ≤ cap := by
      apply (le_div_iff₀ hb).2
      linarith only [hx,hlog]
    rw [hE] at hcap
    have hraw := (div_le_iff₀ hu).mp hcap
    simp_rw [gibbs_weight_factor]
    change (∑ k, rowFactor e κ β r*u k*magSq l k) ≤ cap*∑ k, rowFactor e κ β r*u k
    simp_rw [mul_assoc,←Finset.mul_sum]
    calc
      _ ≤ rowFactor e κ β r * (cap*∑ k, u k) :=
        mul_le_mul_of_nonneg_left hraw (Real.exp_pos _).le
      _ = _ := by ring
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hrow r)
  rw [←Finset.mul_sum] at hall
  obtain ⟨j,_⟩ := top_witness N
  let : Nonempty (StateIndex N) := ⟨j⟩
  have hZ : 0<∑ i, weight e κ β i := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hmean : mean (weight e κ β) (fun i => magSq (spinLabel i) i.2) ≤ cap := by
    unfold mean
    apply (div_le_iff₀ hZ).2
    simpa only [Fintype.sum_sigma,spinLabel] using! hall
  apply (div_le_div_of_nonneg_right hmean (sq_nonneg (N:ℝ))).trans
  apply le_of_eq
  dsimp [b,cap]
  field_simp

end
end Squeezing.HybridOrder
