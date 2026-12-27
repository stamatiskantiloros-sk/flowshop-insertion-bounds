/-
  FlowshopBounds/RMD.lean
  Reverse-Dominance Class (min_j b_j ≥ max_j a_j):
  - Exact closed-form formulas for C_k, M(π), F(π), and makespan optimality
  - Lemma 2: Suffix sorting & first-position insertion inequality for insertion-local minima
  - Exact Dual 5-Term Finite Layer-Cake Identity over any LinearOrderedCommRing R
  - Theorem 4A: For every n = m + 1 ≥ 2, any insertion-local minimum π, and any makespan-optimal π*:
    (2n - 1) * F(π) < (n^2 - n + 1) * F(π*)
    (equivalently F(π) / F(π*) < (n^2 - n + 1) / (2n - 1) ~ n / 2 in any ordered field)
-/
import FlowshopBounds.FMD

namespace FlowshopBounds

section RMDNatHelpers

/-- `r * (r - 1) / 2` helper identities in `Nat`. -/
theorem nat_two_mul_tri_prev (r : Nat) :
    2 * (r * (r - 1) / 2) = r * (r - 1) := by
  cases r with
  | zero => rfl
  | succ k =>
    have h1 : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
    simp only [Nat.add_sub_cancel, h1]
    exact nat_two_mul_tri k

theorem nat_rmd_gap_ineq (n r : Nat) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (2 * n - 1) * (n + r * (r - 1) / 2) ≤ (n * n - n + 1) * (r * (r + 1) / 2) + (n * n - 1) := by
  have ht1 := nat_two_mul_tri r
  have ht2 := nat_two_mul_tri_prev r
  -- Multiply both sides by 2!
  -- Need: 2*(2n-1)*n + (2n-1)*r*(r-1) ≤ (n^2-n+1)*r*(r+1) + 2*(n^2-1)
  -- Check r = 1: LHS = 2*(2n-1)*n = 4n^2 - 2n. RHS = (n^2-n+1)*2 + 2n^2 - 2 = 4n^2 - 2n! EQUALITY!
  -- For r ≥ 1, write r = k + 1:
  have hrm : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  let k := r - 1
  have hrk : r = k + 1 := hrm
  have hnm : n = (n - 2) + 2 := (Nat.sub_add_cancel hn).symm
  let d := n - 2
  have hnd : n = d + 2 := hnm
  -- Prove 2 * LHS ≤ 2 * RHS in terms of d, k ≥ 0!
  have h2lhs : 2 * ((2 * n - 1) * (n + r * (r - 1) / 2)) =
      2 * (2 * n - 1) * n + (2 * n - 1) * (r * (r - 1)) := by
    rw [Nat.mul_left_comm 2 (2 * n - 1), Nat.mul_add, ht2, Nat.mul_add,
        Nat.mul_left_comm (2 * n - 1) 2 n, ← Nat.mul_assoc]
  have h2rhs : 2 * ((n * n - n + 1) * (r * (r + 1) / 2) + (n * n - 1)) =
      (n * n - n + 1) * (r * (r + 1)) + 2 * (n * n - 1) := by
    rw [Nat.mul_add, Nat.mul_left_comm 2 (n * n - n + 1), ht1]
  have hmain : 2 * (2 * n - 1) * n + (2 * n - 1) * (r * (r - 1)) ≤
      (n * n - n + 1) * (r * (r + 1)) + 2 * (n * n - 1) := by
    have hnn : n * n - n + 1 = d * d + 3 * d + 3 := by
      rw [hnd]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    have h2n1 : 2 * n - 1 = 2 * d + 3 := by omega
    have hnn1 : n * n - 1 = d * d + 4 * d + 3 := by
      rw [hnd]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    have hrp : r * (r + 1) = k * k + 3 * k + 2 := by
      rw [hrk]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    have hrm' : r * (r - 1) = k * k + k := by
      rw [hrk]; simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    rw [hnn, h2n1, hnn1, hrp, hrm', hnd]
    -- Show LHS ≤ RHS by proving RHS = LHS + d*(d+1)*(k*k) + (3*d*d + 7*d + 6)*k
    have hdiff : (d * d + 3 * d + 3) * (k * k + 3 * k + 2) + 2 * (d * d + 4 * d + 3) =
        2 * (2 * d + 3) * (d + 2) + (2 * d + 3) * (k * k + k) +
        (d * d * (k * k) + d * (k * k) + 3 * (d * d * k) + 7 * (d * k) + 6 * k) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
      have hdk : k * (d * k) = d * (k * k) := Nat.mul_left_comm k d k
      have hddk : d * (d * (3 * k)) = 3 * (d * (d * k)) := by
        rw [Nat.mul_left_comm d 3 k, Nat.mul_left_comm d 3 (d * k)]
      have hdk3 : d * (3 * k) = 3 * (d * k) := Nat.mul_left_comm d 3 k
      have h2dk : 2 * (d * k) = 2 * (d * k) := rfl
      have h3dk : 3 * (d * (k * k)) = 3 * (d * (k * k)) := rfl
      have h3dk2 : d * (3 * (k * k)) = 3 * (d * (k * k)) := Nat.mul_left_comm d 3 (k * k)
      have h2d2 : 2 * (d * d) = 2 * (d * d) := rfl
      have hd2 : d * (d * 2) = 2 * (d * d) := by rw [Nat.mul_comm d 2, Nat.mul_left_comm]
      have h2d : d * 2 = 2 * d := Nat.mul_comm d 2
      have h3d : d * 3 = 3 * d := Nat.mul_comm d 3
      have h2k : k * 2 = 2 * k := Nat.mul_comm k 2
      have h3k : k * 3 = 3 * k := Nat.mul_comm k 3
      have hkk2 : k * k * 2 = 2 * (k * k) := Nat.mul_comm (k * k) 2
      have hd2k2 : d * (d * (k * k)) = d * d * (k * k) := (Nat.mul_assoc d d (k * k)).symm
      omega
    omega
  omega

theorem nat_rmd_barrier_ineq (n r : Nat) (hn : 2 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) :
    (n * n - 1) * (n - r) ≤ ((n * n - n + 1) - (2 * n - 1)) * (n + r * (r - 1) / 2) := by
  have ht2 := nat_two_mul_tri_prev r
  let d := n - 2
  have hnd : n = d + 2 := (Nat.sub_add_cancel hn).symm
  let s := r - 2
  have hrs : r = s + 2 := (Nat.sub_add_cancel hr).symm
  let u := n - r
  have hnu : n = r + u := (Nat.add_sub_of_le hrn).symm
  have hcoeff : (n * n - n + 1) - (2 * n - 1) = d * (d + 1) := by
    rw [hnd]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  have hnn1 : n * n - 1 = (d + 1) * (d + 3) := by
    rw [hnd]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  have hsu : s + u = d := by omega
  have h2rhs : 2 * (((n * n - n + 1) - (2 * n - 1)) * (n + r * (r - 1) / 2)) =
      d * (d + 1) * (2 * n + r * (r - 1)) := by
    rw [hcoeff, Nat.mul_left_comm 2 (d * (d + 1))]
    congr 1
    rw [Nat.mul_add, ht2]
  have hcore : 2 * (d + 3) * u ≤ d * (2 * n + r * (r - 1)) := by
    have hrm : r * (r - 1) = s * s + 3 * s + 2 := by
      rw [hrs]
      have hs2 : s + 2 - 1 = s + 1 := by omega
      rw [hs2]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    rw [hrm, hnu, hrs]
    have h6 : 6 * u ≤ 6 * d := Nat.mul_le_mul_left 6 (by omega)
    have h1 : 2 * (s + 2 + u) + (s * s + 3 * s + 2) = 2 * u + 6 + (s * s + 5 * s) := by omega
    rw [h1, Nat.mul_add d (2 * u + 6), Nat.mul_add d (2 * u) 6, Nat.mul_left_comm d 2 u, Nat.mul_comm d 6]
    have hlhs_exp : 2 * (d + 3) * u = 2 * (d * u) + 6 * u := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
    rw [hlhs_exp]
    omega
  have hmul := Nat.mul_le_mul_left (d + 1) hcore
  have hlhs_eq : (d + 1) * (2 * (d + 3) * u) = 2 * ((n * n - 1) * (n - r)) := by
    rw [hnn1]; change (d + 1) * (2 * (d + 3) * u) = 2 * ((d + 1) * (d + 3) * u)
    rw [Nat.mul_assoc 2 (d + 3) u, Nat.mul_left_comm (d + 1) 2 ((d + 3) * u), ← Nat.mul_assoc (d + 1) (d + 3) u]
  have hrhs_eq : (d + 1) * (d * (2 * n + r * (r - 1))) =
      d * (d + 1) * (2 * n + r * (r - 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (d + 1) d]
  rw [hlhs_eq, hrhs_eq, ← h2rhs] at hmul
  omega

end RMDNatHelpers

section RMD

variable {R : Type} [LinearOrderedCommRing R]

open LinearOrderedCommRing

/-- Second-machine (reverse) dominance: every machine-1 time is ≤ every machine-2 time. -/
def isRMD {n : Nat} (inst : FlowShop R n) : Prop :=
  ∀ j k : Fin n, inst.a j ≤ inst.b k

/-! ### Closed-form RMD formulas -/

theorem rmd_m2CompAux {m : Nat} (inst : FlowShop R (m + 1)) (hRMD : isRMD inst) (π : Perm (m + 1))
    (k : Nat) (hk : k < m + 1) :
    m2CompAux inst π k hk =
      inst.a (π 0) + sumFin (fun i : Fin (k + 1) => inst.b (π ⟨i.val, by omega⟩)) := by
  induction k with
  | zero =>
    unfold m2CompAux
    simp only [sumFin_succ, sumFin_zero, zero_add]
    rfl
  | succ j ih =>
    unfold m2CompAux
    rw [ih (by omega)]
    -- Show m1Comp (j + 1) ≤ a (π 0) + Σ_{i=0}^j b (π i)
    have hm1_le : m1Comp inst π ⟨j + 1, hk⟩ ≤
        inst.a (π 0) + sumFin (fun i : Fin (j + 1) => inst.b (π ⟨i.val, by omega⟩)) := by
      unfold m1Comp
      rw [sumFin_succ_front (fun i : Fin (j + 2) => inst.a (π ⟨i.val, by omega⟩))]
      apply add_le_add_left
      apply sumFin_le_sumFin
      intro i
      exact hRMD _ _
    rw [rmax_eq_right hm1_le, add_assoc]
    rw [sumFin_succ (fun i : Fin (j + 2) => inst.b (π ⟨i.val, by omega⟩))]
    rfl

theorem rmd_m2Comp {m : Nat} (inst : FlowShop R (m + 1)) (hRMD : isRMD inst) (π : Perm (m + 1))
    (k : Fin (m + 1)) :
    m2Comp inst π k =
      inst.a (π 0) + sumFin (fun i : Fin (k.val + 1) => inst.b (π ⟨i.val, by omega⟩)) :=
  rmd_m2CompAux inst hRMD π k.val k.isLt

theorem rmd_makespan {m : Nat} (inst : FlowShop R (m + 1)) (hRMD : isRMD inst) (π : Perm (m + 1)) :
    makespan inst π = inst.a (π 0) + sumFin inst.b := by
  change m2Comp inst π (Fin.last m) = inst.a (π 0) + sumFin inst.b
  rw [rmd_m2Comp inst hRMD π (Fin.last m)]
  congr 1
  have h1 : sumFin (fun i : Fin ((Fin.last m).val + 1) => inst.b (π ⟨i.val, by omega⟩)) =
      sumFin (fun i : Fin (m + 1) => inst.b (π i)) := sumFin_congr (fun _ => rfl)
  rw [h1, sumFin_perm inst.b π]

theorem rmd_totalFlow {m : Nat} (inst : FlowShop R (m + 1)) (hRMD : isRMD inst) (π : Perm (m + 1)) :
    totalFlow inst π =
      natCast (m + 1) * inst.a (π 0) +
      sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (π k)) := by
  unfold totalFlow
  have h1 : sumFin (fun k : Fin (m + 1) => m2Comp inst π k) =
      sumFin (fun k : Fin (m + 1) =>
        inst.a (π 0) + sumFin (fun i : Fin (k.val + 1) => inst.b (π ⟨i.val, by omega⟩))) :=
    sumFin_congr (fun k => rmd_m2Comp inst hRMD π k)
  rw [h1, sumFin_add, sumFin_const, sumFin_prefix_sums (fun k : Fin (m + 1) => inst.b (π k))]

theorem rmd_makespanOptimal_iff {m : Nat} (inst : FlowShop R (m + 1)) (hRMD : isRMD inst)
    (π : Perm (m + 1)) :
    isMakespanOptimal inst π ↔ ∀ j : Fin (m + 1), inst.a (π 0) ≤ inst.a j := by
  constructor
  · intro hopt j
    let σ := π.comp (swapPerm (π.invFun j) 0)
    have hle := hopt σ
    rw [rmd_makespan inst hRMD π, rmd_makespan inst hRMD σ] at hle
    have hσ0 : σ 0 = j := by
      change π (swapFun (π.invFun j) 0 0) = j
      unfold swapFun
      by_cases hp : (0 : Fin (m + 1)) = π.invFun j
      · rw [if_pos hp]; exact (congrArg π hp).trans (π.right_inv j)
      · rw [if_neg hp, if_pos rfl]; exact π.right_inv j
    rw [hσ0] at hle
    have h2 := add_le_add_right hle (-(sumFin inst.b))
    rwa [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at h2
  · intro hmin σ
    rw [rmd_makespan inst hRMD π, rmd_makespan inst hRMD σ]
    exact add_le_add_right (hmin (σ 0)) _

/-! ### Lemma 2: Suffix sorting and first-position insertion inequality -/

theorem rmd_localMin_suffix_adj {m : Nat} (inst : FlowShop R (m + 1)) (hRMD : isRMD inst)
    (π : Perm (m + 1)) (hloc : isInsertLocalMin inst π)
    (i : Fin m) (hi : i.val + 1 < m) :
    inst.b (π i.succ) ≤ inst.b (π ⟨i.val + 2, by omega⟩) := by
  let i0 : Fin (m + 1) := i.succ
  have hi0 : i0.val + 1 < m + 1 := by dsimp [i0]; omega
  let i1 : Fin (m + 1) := ⟨i0.val + 1, hi0⟩
  let π' := π.insertNeighbor i0 i1
  have hπ'_eq : ∀ k : Fin (m + 1), π' k = π (swapFun i0 i1 k) := by
    intro k
    change π (Perm.insertPos i0 i1 k) = π (swapFun i0 i1 k)
    rw [Perm.insertPos_adj i0 hi0 k]
    congr 1; unfold swapFun
    by_cases h1 : k = i0
    · rw [h1, if_pos rfl, if_pos rfl]
    · by_cases h2 : k = i1
      · have hne : i1.val ≠ i0.val := by dsimp [i0, i1]; omega
        rw [h2, if_neg hne, if_pos rfl, if_neg (fun h => hne (congrArg Fin.val h)), if_pos rfl]
      · have hne1 : k.val ≠ i0.val := fun h => h1 (Fin.ext h)
        have hne2 : k.val ≠ i0.val + 1 := fun h => h2 (Fin.ext h)
        rw [if_neg hne1, if_neg hne2, if_neg h1, if_neg h2]
  have hπ'_0 : π' 0 = π 0 := by
    rw [hπ'_eq]; unfold swapFun
    have h1 : (0 : Fin (m + 1)) ≠ i0 := fun h => by have := congrArg Fin.val h; simp [i0] at this
    have h2 : (0 : Fin (m + 1)) ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
    simp [h1, h2]
  have hπ'_opt : isMakespanOptimal inst π' := by
    rw [rmd_makespanOptimal_iff inst hRMD π', hπ'_0]
    exact (rmd_makespanOptimal_iff inst hRMD π).mp hloc.1
  have hle := hloc.2 i0 i1 hπ'_opt
  rw [rmd_totalFlow inst hRMD π, rmd_totalFlow inst hRMD π', hπ'_0] at hle
  have hle' := add_le_add_left hle (-(natCast (m + 1) * inst.a (π 0)))
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at hle'
  have hsum_eq : sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (π' k)) =
      sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (π (swapFun i0 i1 k))) :=
    sumFin_congr (fun k => by rw [hπ'_eq])
  rw [hsum_eq] at hle'
  have hdiff := weighted_swap_diff (fun k => inst.b (π k)) i0 i1 (by dsimp [i0, i1]; omega)
  have hsub1 : i1.val - i0.val = 1 := by dsimp [i0, i1]; omega
  rw [hsub1, natCast_succ, natCast_zero, zero_add, one_mul, one_mul] at hdiff
  have h2 := add_le_add_right hle' (inst.b (π i0))
  rw [hdiff] at h2
  have h3 := add_le_add_left h2 (-(sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (π k))))
  rwa [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h3

theorem rmd_localMin_suffix_sorted {m : Nat} (inst : FlowShop R (m + 1)) (hRMD : isRMD inst)
    (π : Perm (m + 1)) (hloc : isInsertLocalMin inst π) :
    ∀ i j : Fin m, i.val ≤ j.val → inst.b (π i.succ) ≤ inst.b (π j.succ) := by
  intro i j hij
  obtain ⟨iv, hiv⟩ := i
  obtain ⟨jv, hjv⟩ := j
  dsimp at hij
  have hstep : ∀ d : Nat, ∀ h : iv + d < m,
      inst.b (π ⟨iv + 1, by omega⟩) ≤ inst.b (π ⟨iv + d + 1, by omega⟩) := by
    intro d
    induction d with
    | zero => intro _; exact le_refl _
    | succ d' ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := rmd_localMin_suffix_adj inst hRMD π hloc ⟨iv + d', by omega⟩ (by dsimp; omega)
      have hcast2 : (⟨iv + d' + 2, by omega⟩ : Fin (m + 1)) = ⟨iv + (d' + 1) + 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hcast2] at h2
      exact le_trans h1 h2
  have heq : iv + (jv - iv) = jv := Nat.add_sub_of_le hij
  have hres := hstep (jv - iv) (by omega)
  have hcast : (⟨iv + (jv - iv) + 1, by omega⟩ : Fin (m + 1)) = ⟨jv + 1, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  rw [hcast] at hres
  exact hres

theorem insertPosVal_step_front (q k : Nat) (hq : 0 < q) :
    Perm.insertPosVal q 0 k =
      let v := Perm.insertPosVal (q - 1) 0 k
      if v = q - 1 then q else if v = q then q - 1 else v := by
  dsimp only
  have hlhs : Perm.insertPosVal q 0 k =
      if k = 0 then q else if k ≤ q then k - 1 else k := by
    unfold Perm.insertPosVal
    rw [if_neg (by omega), if_pos hq, if_neg (by omega)]
  have hrhs : Perm.insertPosVal (q - 1) 0 k =
      if 0 < q - 1 then
        if k = 0 then q - 1 else if k ≤ q - 1 then k - 1 else k
      else k := by
    unfold Perm.insertPosVal
    by_cases h1 : 0 < q - 1
    · rw [if_neg (by omega), if_pos h1, if_pos h1, if_neg (by omega)]
    · rw [if_neg (by omega), if_neg h1, if_neg h1]
  rw [hlhs, hrhs]
  repeat (first | split | omega)

/-- Moving position `p.succ` (`≥ 1`) to position `0` changes `Σ (m+1-k) f(k)` by
    `Σ_{k < p.succ} (f p.succ - f k)`. -/
theorem weighted_insert_front_diff {m : Nat} (f : Fin (m + 1) → R) (p : Fin m) :
    sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f (Perm.insertPos p.succ 0 k)) -
    sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) =
    sumFin (fun k : Fin (m + 1) => if k.val < p.succ.val then f p.succ - f k else 0) := by
  have haux : ∀ (q : Nat) (hq : q < m + 1) (f : Fin (m + 1) → R),
      sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f (Perm.insertPos ⟨q, hq⟩ 0 k)) -
      sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) =
      sumFin (fun k : Fin (m + 1) => if k.val < q then f ⟨q, hq⟩ - f k else 0) := by
    intro q
    induction q with
    | zero =>
      intro hq f
      have hlhs : (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f (Perm.insertPos ⟨0, hq⟩ 0 k)) =
          (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) := by
        funext k; congr 2
      rw [hlhs, sub_self_eq_zero]
      symm
      have hz : sumFin (fun k : Fin (m + 1) => if k.val < 0 then f ⟨0, hq⟩ - f k else 0) =
          sumFin (fun _ : Fin (m + 1) => (0 : R)) := by
        apply sumFin_congr; intro k; rw [if_neg (by omega)]
      rw [hz, sumFin_const, mul_zero]
    | succ q' ih =>
      intro hq f
      let q0 : Fin (m + 1) := ⟨q', by omega⟩
      let q1 : Fin (m + 1) := ⟨q' + 1, hq⟩
      let f1 : Fin (m + 1) → R := fun k => f (swapFun q0 q1 k)
      have hcomp : ∀ k : Fin (m + 1),
          f (Perm.insertPos q1 0 k) = f1 (Perm.insertPos q0 0 k) := by
        intro k; unfold f1; congr 1; apply Fin.ext
        have hstep := insertPosVal_step_front (q' + 1) k.val (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        change Perm.insertPosVal (q' + 1) 0 k.val = (swapFun q0 q1 (Perm.insertPos q0 0 k)).val
        rw [hstep]
        let v := Perm.insertPos q0 0 k
        have hv : v.val = Perm.insertPosVal q' 0 k.val := rfl
        rw [← hv]; unfold swapFun
        by_cases h1 : v = q0
        · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
        · have h1' : v.val ≠ q' := fun h => h1 (Fin.ext h)
          rw [if_neg h1, if_neg h1']
          by_cases h2 : v = q1
          · rw [if_pos h2, if_pos (congrArg Fin.val h2)]
          · have h2' : v.val ≠ q' + 1 := fun h => h2 (Fin.ext h)
            rw [if_neg h2, if_neg h2']
      have hih := ih (by omega) f1
      have hswap := weighted_swap_diff f q0 q1 (by dsimp [q0, q1]; omega)
      have hsub1 : q1.val - q0.val = 1 := by dsimp [q0, q1]; omega
      rw [hsub1, natCast_succ, natCast_zero, zero_add, one_mul, one_mul] at hswap
      have hswap_sub : sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f1 k) -
          sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) = f q1 - f q0 := by
        apply add_right_cancel (c := sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) + f q0)
        calc (sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f1 k) -
               sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k)) +
               (sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) + f q0)
            = sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f1 k) + f q0 := by
              rw [← add_assoc, sub_add_cancel]
          _ = sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) + f q1 := hswap
          _ = (f q1 - f q0) + (sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) + f q0) := by
              rw [add_comm (sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k)) (f q0),
                  ← add_assoc, sub_add_cancel, add_comm]
      have hS0 : sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f (Perm.insertPos q1 0 k)) =
          sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f1 (Perm.insertPos q0 0 k)) :=
        sumFin_congr (fun k => by rw [hcomp])
      rw [hS0]
      have hteles : ∀ a b c : R, a - c = (a - b) + (b - c) := by
        intro a b c; simp only [sub_eq_add_neg]
        rw [add_assoc, ← add_assoc (-b) b (-c), add_left_neg, zero_add]
      rw [hteles _ (sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f1 k)) _, hih, hswap_sub]
      have hf1q0 : f1 q0 = f q1 := by unfold f1 swapFun; simp
      have hsum_eq : sumFin (fun k : Fin (m + 1) => if k.val < q' then f1 q0 - f1 k else 0) =
          sumFin (fun k : Fin (m + 1) => if k.val < q' then f q1 - f k else 0) := by
        apply sumFin_congr; intro k
        by_cases hk : k.val < q'
        · rw [if_pos hk, if_pos hk, hf1q0]
          have hf1k : f1 k = f k := by
            unfold f1 swapFun
            have a : k ≠ q0 := fun h => by have := congrArg Fin.val h; dsimp [q0] at this; omega
            have b : k ≠ q1 := fun h => by have := congrArg Fin.val h; dsimp [q1] at this; omega
            rw [if_neg a, if_neg b]
          rw [hf1k]
        · rw [if_neg hk, if_neg hk]
      rw [hsum_eq]
      have hupd : (fun k : Fin (m + 1) => if k.val < q' + 1 then f q1 - f k else 0) =
          updateFin (fun k : Fin (m + 1) => if k.val < q' then f q1 - f k else 0) q0 (f q1 - f q0) := by
        funext k; unfold updateFin
        by_cases hkq0 : k = q0
        · subst hkq0; simp [q0]
        · rw [if_neg hkq0]; dsimp only
          have hne : k.val ≠ q' := fun h => hkq0 (Fin.ext h)
          by_cases hk : k.val < q' + 1
          · have hk2 : k.val < q' := by omega
            rw [if_pos hk, if_pos hk2]
          · have hk2 : ¬(k.val < q') := by omega
            rw [if_neg hk, if_neg hk2]
      rw [hupd]
      have hu := sumFin_update (fun k : Fin (m + 1) => if k.val < q' then f q1 - f k else 0) q0 (f q1 - f q0)
      have hq0_zero : (if q0.val < q' then f q1 - f q0 else (0 : R)) = 0 := by rw [if_neg (by dsimp [q0]; omega)]
      rw [hq0_zero, add_zero] at hu
      exact hu.symm
  exact haux p.succ.val p.succ.isLt f

theorem rmd_localMin_insert_front {m : Nat} (inst : FlowShop R (m + 1)) (hRMD : isRMD inst)
    (π : Perm (m + 1)) (hloc : isInsertLocalMin inst π)
    (p : Fin m) (helig : ∀ j : Fin (m + 1), inst.a (π p.succ) ≤ inst.a j) :
    0 ≤ sumFin (fun k : Fin (m + 1) => if k.val < p.succ.val then inst.b (π p.succ) - inst.b (π k) else 0) := by
  let π' := π.insertNeighbor p.succ 0
  have hπ'_0 : π' 0 = π p.succ := by
    change π (Perm.insertPos p.succ 0 0) = π p.succ
    congr 1; apply Fin.ext
    change Perm.insertPosVal p.succ.val 0 0 = p.succ.val
    unfold Perm.insertPosVal
    rw [if_neg (by simp), if_pos (by simp), if_neg (by simp), if_pos rfl]
  have hπ'_opt : isMakespanOptimal inst π' := by
    rw [rmd_makespanOptimal_iff inst hRMD π', hπ'_0]
    exact helig
  have ha_eq : inst.a (π' 0) = inst.a (π 0) :=
    le_antisymm (hπ'_0 ▸ helig (π 0)) ((rmd_makespanOptimal_iff inst hRMD π).mp hloc.1 (π' 0))
  have hle := hloc.2 p.succ 0 hπ'_opt
  rw [rmd_totalFlow inst hRMD π, rmd_totalFlow inst hRMD π', ha_eq] at hle
  have hle' := add_le_add_left hle (-(natCast (m + 1) * inst.a (π 0)))
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at hle'
  have hsub := sub_nonneg.mpr hle'
  change 0 ≤ sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (π (Perm.insertPos p.succ 0 k))) -
      sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (π k)) at hsub
  rw [weighted_insert_front_diff (fun k => inst.b (π k)) p] at hsub
  exact hsub

/-! ### Dual 5-Term Finite Layer-Cake Bound and Theorem 4A -/

/-- Weight function of the sorted RMD schedule placing `y idx` FIRST. -/
def wRMD (m : Nat) (idx k : Fin (m + 1)) : R :=
  if k = idx then natCast (m + 1)
  else if k.val < idx.val then natCast (m - k.val)
  else natCast (m + 1 - k.val)

theorem sumFin_wRMD_tail_nat (m : Nat) (idx : Fin (m + 1)) (t : Nat) (ht : t ≤ m) :
    sumFin (fun k : Fin (m + 1) => if t < k.val then wRMD (R := R) m idx k else 0) =
      if t < idx.val then natCast ((m + 1) + (m - t) * (m - t - 1) / 2)
      else natCast ((m - t) * (m - t + 1) / 2) := by
  have haux : ∀ (r : Nat) (t : Nat) (ht : t + r = m),
      sumFin (fun k : Fin (m + 1) => if t < k.val then wRMD (R := R) m idx k else 0) =
        if t < idx.val then natCast ((m + 1) + r * (r - 1) / 2)
        else natCast (r * (r + 1) / 2) := by
    intro r
    induction r with
    | zero =>
      intro t ht
      have htm : t = m := by omega
      rw [htm]
      have hzero : sumFin (fun k : Fin (m + 1) => if m < k.val then wRMD (R := R) m idx k else 0) =
          sumFin (fun _ : Fin (m + 1) => (0 : R)) := by
        apply sumFin_congr; intro k; rw [if_neg (by have := k.isLt; omega)]
      rw [hzero, sumFin_const, mul_zero]
      have hneg : ¬(m < idx.val) := by have := idx.isLt; omega
      rw [if_neg hneg]; rfl
    | succ r' ih =>
      intro t ht
      let t1 : Fin (m + 1) := ⟨t + 1, by omega⟩
      have hupd : (fun k : Fin (m + 1) => if t < k.val then wRMD (R := R) m idx k else 0) =
          updateFin (fun k : Fin (m + 1) => if t + 1 < k.val then wRMD (R := R) m idx k else 0)
            t1 (wRMD (R := R) m idx t1) := by
        funext k; unfold updateFin
        by_cases hkt1 : k = t1
        · subst hkt1; simp [t1]
        · rw [if_neg hkt1]; dsimp only
          have hne : k.val ≠ t + 1 := fun h => hkt1 (Fin.ext h)
          by_cases hk : t < k.val
          · have hk2 : t + 1 < k.val := by omega
            rw [if_pos hk, if_pos hk2]
          · have hk2 : ¬(t + 1 < k.val) := by omega
            rw [if_neg hk, if_neg hk2]
      rw [hupd]
      have hu := sumFin_update (fun k : Fin (m + 1) => if t + 1 < k.val then wRMD (R := R) m idx k else 0)
        t1 (wRMD (R := R) m idx t1)
      have ht1z : (if t + 1 < t1.val then wRMD (R := R) m idx t1 else 0) = 0 := by
        rw [if_neg (by dsimp [t1]; omega)]
      rw [ht1z, add_zero] at hu
      rw [hu, ih (t + 1) (by omega)]
      unfold wRMD
      by_cases h1 : t1 = idx
      · have htid : t < idx.val := by rw [← h1]; dsimp [t1]; omega
        have ht1id : ¬(t + 1 < idx.val) := by rw [← h1]; dsimp [t1]; omega
        rw [if_pos htid, if_neg ht1id, if_pos h1, ← natCast_add]
        have hnat : r' * (r' + 1) / 2 + (m + 1) = (m + 1) + (r' + 1) * (r' + 1 - 1) / 2 := by
          simp only [Nat.add_sub_cancel]; rw [Nat.mul_comm (r' + 1) r', Nat.add_comm]
        rw [hnat]
      · by_cases h2 : t1.val < idx.val
        · have htid : t < idx.val := by dsimp [t1] at h2; omega
          have ht1id : t + 1 < idx.val := by dsimp [t1] at h2; exact h2
          rw [if_pos htid, if_pos ht1id, if_neg h1, if_pos h2]
          have hsub : m - t1.val = r' := by dsimp [t1]; omega
          rw [hsub, ← natCast_add]
          have hnat : (m + 1) + r' * (r' - 1) / 2 + r' = (m + 1) + (r' + 1) * (r' + 1 - 1) / 2 := by
            simp only [Nat.add_sub_cancel]
            have hcomm : (r' + 1) * r' = r' * (r' + 1) := Nat.mul_comm _ _
            rw [hcomm, Nat.add_assoc]
            congr 1
            cases r' with
            | zero => rfl
            | succ k =>
              simp only [Nat.add_sub_cancel]
              have hc : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
              rw [hc]; exact nat_tri_succ k
          rw [hnat]
        · have htid : ¬(t < idx.val) := by
            have hne : t + 1 ≠ idx.val := fun h => h1 (Fin.ext h)
            dsimp [t1] at h2; omega
          have ht1id : ¬(t + 1 < idx.val) := by dsimp [t1] at h2; exact h2
          rw [if_neg htid, if_neg ht1id, if_neg h1, if_neg h2]
          have hsub : m + 1 - t1.val = r' + 1 := by dsimp [t1]; omega
          rw [hsub, ← natCast_add, nat_tri_succ r']
  exact haux (m - t) t (by omega)

theorem sumFin_wRMD_total (m : Nat) (idx : Fin (m + 1)) :
    sumFin (wRMD (R := R) m idx) = natCast ((m + 1) * (m + 2) / 2) := by
  rw [sumFin_succ_front]
  have htail : sumFin (fun i : Fin m => wRMD (R := R) m idx i.succ) =
      sumFin (fun k : Fin (m + 1) => if 0 < k.val then wRMD (R := R) m idx k else 0) := by
    rw [sumFin_succ_front (fun k : Fin (m + 1) => if 0 < k.val then wRMD (R := R) m idx k else 0)]
    rw [if_neg (by simp), zero_add]
    apply sumFin_congr; intro i; rw [if_pos (by simp)]
  rw [htail, sumFin_wRMD_tail_nat m idx 0 (Nat.zero_le m)]
  unfold wRMD
  by_cases h0 : (0 : Fin (m + 1)) = idx
  · have hneg : ¬(0 < idx.val) := by rw [← h0]; simp
    rw [if_pos h0, if_neg hneg, add_comm, ← natCast_add]
    simp only [Nat.sub_zero]; rw [nat_tri_succ m]
  · have hpos : 0 < idx.val := by
      have hne : idx.val ≠ 0 := fun h => h0 (Fin.ext h.symm); omega
    have hpos' : (0 : Fin (m + 1)).val < idx.val := hpos
    rw [if_neg h0, if_pos hpos', if_pos hpos]
    have hsub : m - (0 : Fin (m + 1)).val = m := by simp
    rw [hsub, add_comm, ← natCast_add]
    simp only [Nat.sub_zero]
    have hnat : m + 1 + m * (m - 1) / 2 + m = (m + 1) * (m + 2) / 2 := by
      have h1 := nat_two_mul_tri_prev m
      have h2 := nat_two_mul_tri (m + 1)
      have h3 : (m + 1) * (m + 2) = 2 * (m + 1) + m * (m - 1) + 2 * m := by
        cases m with
        | zero => rfl
        | succ k => simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      omega
    rw [hnat]

/-- **Dual 5-Term Finite Layer-Cake Bound** on any sorted array `y : Fin (m+1) → R` (`n = m + 1 ≥ 2`)
    with `i < j`: if `y j - y i ≤ Σ_{k < i} (y i - y k)`, then
    `natCast ((n^2 - n + 1) - (2n - 1)) * (natCast (n*(n+1)/2) * y 0) ≤ (n^2 - n + 1) * W(y, i) - (2n - 1) * W(y, j)`. -/
theorem rmd_sorted_layer_cake_bound {m : Nat} (hm : 1 ≤ m) (y : Fin (m + 1) → R)
    (hsort : ∀ a b : Fin (m + 1), a.val ≤ b.val → y a ≤ y b)
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (hloc : y j - y i ≤ sumFin (fun k : Fin (m + 1) => if k.val < i.val then y i - y k else 0)) :
    natCast (((m + 1) * (m + 1) - (m + 1) + 1 - (2 * (m + 1) - 1)) * ((m + 1) * (m + 2) / 2)) * y 0 ≤
      natCast ((m + 1) * (m + 1) - (m + 1) + 1) * sumFin (fun k : Fin (m + 1) => wRMD m i k * y k) -
      natCast (2 * (m + 1) - 1) * sumFin (fun k : Fin (m + 1) => wRMD m j k * y k) := by
  let n := m + 1
  have hn2 : 2 ≤ n := by omega
  let A_c : Nat := n * n - n + 1
  let B_c : Nat := 2 * n - 1
  have hBA : B_c ≤ A_c := by
    have hnd : n = (n - 2) + 2 := (Nat.sub_add_cancel hn2).symm
    dsimp [A_c, B_c]; rw [hnd]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  let δ : Fin m → R := fun t => y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩
  have hδ : ∀ t : Fin m, 0 ≤ δ t := fun t => sub_nonneg.mpr (hsort _ _ (by dsimp; omega))
  have hWi := weighted_sum_telescope (wRMD (R := R) m i) y
  have hWj := weighted_sum_telescope (wRMD (R := R) m j) y
  rw [sumFin_wRMD_total m i] at hWi
  rw [sumFin_wRMD_total m j] at hWj
  have hadd_sub : ∀ a b c : R, (a + b) - (a + c) = b - c := by
    intro a b c
    rw [sub_eq_add_neg, neg_add, add_assoc, ← add_assoc b (-a) (-c), add_comm b (-a),
        add_assoc (-a) b (-c), ← add_assoc a (-a), add_right_neg, zero_add, ← sub_eq_add_neg]
  have hgap_δ : y j - y i = sumFin (fun t : Fin m => if i.val ≤ t.val ∧ t.val < j.val then δ t else 0) := by
    have hj := fin_telescope y j
    have hi := fin_telescope y i
    rw [sumFin_prefix_indicator δ j.val (by omega)] at hj
    rw [sumFin_prefix_indicator δ i.val (by omega)] at hi
    have hdiff : y j - y i =
        sumFin (fun t : Fin m => if t.val < j.val then δ t else 0) -
        sumFin (fun t : Fin m => if t.val < i.val then δ t else 0) := by rw [hj, hi, hadd_sub]
    rw [hdiff, ← sumFin_sub]
    apply sumFin_congr; intro t
    by_cases h1 : t.val < i.val
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega), sub_self_eq_zero]
    · by_cases h2 : t.val < j.val
      · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩, sub_eq_add_neg, neg_zero, add_zero]
      · rw [if_neg h2, if_neg h1, if_neg (by omega), sub_self_eq_zero]
  have hbelow_δ : sumFin (fun k : Fin (m + 1) => if k.val < i.val then y i - y k else 0) =
      sumFin (fun t : Fin m => if t.val < i.val then natCast (t.val + 1) * δ t else 0) := by
    have hstep1 : sumFin (fun k : Fin (m + 1) => if k.val < i.val then y i - y k else 0) =
        sumFin (fun k : Fin (m + 1) =>
          sumFin (fun t : Fin m => if k.val ≤ t.val ∧ t.val < i.val then δ t else 0)) := by
      apply sumFin_congr; intro k
      by_cases hki : k.val < i.val
      · rw [if_pos hki]
        have hi := fin_telescope y i
        have hk := fin_telescope y k
        rw [sumFin_prefix_indicator δ i.val (by omega)] at hi
        rw [sumFin_prefix_indicator δ k.val (by omega)] at hk
        have hdiff : y i - y k =
            sumFin (fun t : Fin m => if t.val < i.val then δ t else 0) -
            sumFin (fun t : Fin m => if t.val < k.val then δ t else 0) := by rw [hi, hk, hadd_sub]
        rw [hdiff, ← sumFin_sub]
        apply sumFin_congr; intro t
        by_cases h1 : t.val < k.val
        · rw [if_pos (by omega), if_pos h1, if_neg (by omega), sub_self_eq_zero]
        · by_cases h2 : t.val < i.val
          · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩, sub_eq_add_neg, neg_zero, add_zero]
          · rw [if_neg h2, if_neg h1, if_neg (by omega), sub_self_eq_zero]
      · rw [if_neg hki]; symm
        have hz : sumFin (fun t : Fin m => if k.val ≤ t.val ∧ t.val < i.val then δ t else 0) =
            sumFin (fun _ : Fin m => (0 : R)) := by
          apply sumFin_congr; intro t; rw [if_neg (by omega)]
        rw [hz, sumFin_const, mul_zero]
    rw [hstep1, sumFin_comm]
    apply sumFin_congr; intro t
    by_cases hti : t.val < i.val
    · rw [if_pos hti]
      have hcnt : sumFin (fun k : Fin (m + 1) => if k.val ≤ t.val ∧ t.val < i.val then δ t else 0) =
          sumFin (fun k : Fin (m + 1) => if k.val < t.val + 1 then (1 : R) else 0) * δ t := by
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro k
        by_cases hkt : k.val ≤ t.val
        · rw [if_pos ⟨hkt, hti⟩, if_pos (by omega), one_mul]
        · rw [if_neg (fun h => hkt h.1), if_neg (by omega), zero_mul]
      rw [hcnt]; congr 1
      have hpref := sumFin_prefix_indicator (fun _ : Fin (m + 1) => (1 : R)) (t.val + 1) (by have := t.isLt; omega)
      rw [← hpref, sumFin_const, mul_one]
    · rw [if_neg hti]
      have hz : sumFin (fun k : Fin (m + 1) => if k.val ≤ t.val ∧ t.val < i.val then δ t else 0) =
          sumFin (fun _ : Fin (m + 1) => (0 : R)) := by
        apply sumFin_congr; intro k; rw [if_neg (fun h => hti h.2)]
      rw [hz, sumFin_const, mul_zero]
  rw [hWi, hWj, left_distrib, left_distrib]
  have hconst : natCast A_c * (natCast (n * (n + 1) / 2) * y 0) -
      natCast B_c * (natCast (n * (n + 1) / 2) * y 0) =
      natCast ((A_c - B_c) * (n * (n + 1) / 2)) * y 0 := by
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← natCast_mul, ← natCast_mul]
    have hnat : B_c * (n * (n + 1) / 2) + (A_c - B_c) * (n * (n + 1) / 2) = A_c * (n * (n + 1) / 2) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hBA]
    have hsub : (natCast (A_c * (n * (n + 1) / 2)) : R) - natCast (B_c * (n * (n + 1) / 2)) =
        natCast ((A_c - B_c) * (n * (n + 1) / 2)) := by
      rw [← hnat, natCast_add, add_comm, add_sub_cancel]
    rw [hsub]
  have hsum_nonneg : 0 ≤
      natCast A_c * sumFin (fun t : Fin m =>
        sumFin (fun k : Fin (m + 1) => if t.val < k.val then wRMD (R := R) m i k else 0) * δ t) -
      natCast B_c * sumFin (fun t : Fin m =>
        sumFin (fun k : Fin (m + 1) => if t.val < k.val then wRMD (R := R) m j k else 0) * δ t) := by
    have hloc' : 0 ≤ natCast (n * n - 1) * (
        sumFin (fun t : Fin m => if t.val < i.val then natCast (t.val + 1) * δ t else 0) -
        sumFin (fun t : Fin m => if i.val ≤ t.val ∧ t.val < j.val then δ t else 0)) := by
      rw [← hbelow_δ, ← hgap_δ]
      exact mul_nonneg (natCast_nonneg _) (sub_nonneg.mpr hloc)
    have hpoint : ∀ t : Fin m,
        natCast (n * n - 1) * ((if t.val < i.val then natCast (t.val + 1) * δ t else 0) -
                               (if i.val ≤ t.val ∧ t.val < j.val then δ t else 0)) ≤
        natCast A_c * (sumFin (fun k : Fin (m + 1) => if t.val < k.val then wRMD (R := R) m i k else 0) * δ t) -
        natCast B_c * (sumFin (fun k : Fin (m + 1) => if t.val < k.val then wRMD (R := R) m j k else 0) * δ t) := by
      intro t
      rw [sumFin_wRMD_tail_nat m i t.val (by omega), sumFin_wRMD_tail_nat m j t.val (by omega)]
      let r := m - t.val
      have hr1 : 1 ≤ r := by have := t.isLt; omega
      by_cases hti : t.val < i.val
      · have htj : t.val < j.val := by omega
        have hr2 : 2 ≤ r := by have := j.isLt; omega
        rw [if_pos hti, if_pos htj, if_pos hti, if_neg (by omega), sub_eq_add_neg, neg_zero, add_zero]
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← sub_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
        have hsub : (natCast (A_c * (n + r * (r - 1) / 2)) : R) - natCast (B_c * (n + r * (r - 1) / 2)) =
            natCast ((A_c - B_c) * (n + r * (r - 1) / 2)) := by
          have hnat : B_c * (n + r * (r - 1) / 2) + (A_c - B_c) * (n + r * (r - 1) / 2) =
              A_c * (n + r * (r - 1) / 2) := by rw [← Nat.add_mul, Nat.add_sub_of_le hBA]
          rw [← hnat, natCast_add, add_comm, add_sub_cancel]
        rw [hsub]
        have htr : t.val + 1 = n - r := by omega
        rw [htr]
        exact mul_le_mul_of_nonneg_right (natCast_le_natCast (nat_rmd_barrier_ineq n r hn2 hr2 (by omega))) (hδ t)
      · by_cases htj : t.val < j.val
        · rw [if_neg hti, if_pos htj, if_neg hti, if_pos ⟨by omega, htj⟩]
          rw [sub_eq_add_neg, zero_add, mul_neg]
          rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← natCast_mul, ← natCast_mul]
          have hineq := nat_rmd_gap_ineq n r hn2 hr1
          have hnonneg : (0 : R) ≤ (natCast (A_c * (r * (r + 1) / 2)) - natCast (B_c * (n + r * (r - 1) / 2)) + natCast (n * n - 1)) * δ t := by
            have hcoeff_nn : (0 : R) ≤ natCast (A_c * (r * (r + 1) / 2)) - natCast (B_c * (n + r * (r - 1) / 2)) + natCast (n * n - 1) := by
              have hcast_le : (natCast (B_c * (n + r * (r - 1) / 2)) : R) ≤
                  natCast (A_c * (r * (r + 1) / 2) + (n * n - 1)) := natCast_le_natCast hineq
              rw [natCast_add] at hcast_le
              have h1 := sub_nonneg.mpr hcast_le
              have hre : (natCast (A_c * (r * (r + 1) / 2)) : R) + natCast (n * n - 1) - natCast (B_c * (n + r * (r - 1) / 2)) =
                  natCast (A_c * (r * (r + 1) / 2)) - natCast (B_c * (n + r * (r - 1) / 2)) + natCast (n * n - 1) := by
                simp only [sub_eq_add_neg]
                rw [add_assoc, add_comm (natCast (n * n - 1)), ← add_assoc]
              rwa [hre] at h1
            exact mul_nonneg hcoeff_nn (hδ t)
          have hgoal := add_le_add_right hnonneg (-(natCast (n * n - 1) * δ t))
          rwa [zero_add, right_distrib, add_assoc, add_right_neg, add_zero] at hgoal
        · rw [if_neg hti, if_neg htj, if_neg hti, if_neg (by omega), sub_self_eq_zero, mul_zero]
          rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← natCast_mul, ← natCast_mul]
          have hsub : (natCast (A_c * (r * (r + 1) / 2)) : R) - natCast (B_c * (r * (r + 1) / 2)) =
              natCast ((A_c - B_c) * (r * (r + 1) / 2)) := by
            have hnat : B_c * (r * (r + 1) / 2) + (A_c - B_c) * (r * (r + 1) / 2) =
                A_c * (r * (r + 1) / 2) := by rw [← Nat.add_mul, Nat.add_sub_of_le hBA]
            rw [← hnat, natCast_add, add_comm, add_sub_cancel]
          rw [hsub]
          exact mul_nonneg (natCast_nonneg _) (hδ t)
    have hsum_le := sumFin_le_sumFin hpoint
    rw [sumFin_mul_left, sumFin_sub] at hsum_le
    rw [sumFin_sub, sumFin_mul_left, sumFin_mul_left] at hsum_le
    exact le_trans hloc' hsum_le
  have hrearr : ∀ a b c d : R, (a + b) - (c + d) = (a - c) + (b - d) := by
    intro a b c d; simp only [sub_eq_add_neg, neg_add]
    rw [add_assoc, ← add_assoc b (-c) (-d), add_comm b (-c), add_assoc (-c) b (-d), ← add_assoc]
  rw [hrearr, hconst]
  have := add_le_add_left hsum_nonneg (natCast ((A_c - B_c) * (n * (n + 1) / 2)) * y 0)
  rwa [add_zero] at this

theorem weighted_eq_wRMD {m : Nat} (y : Fin (m + 1) → R) (idx : Fin (m + 1)) :
    sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * y (Perm.insertPos idx 0 k)) =
    sumFin (fun k : Fin (m + 1) => wRMD m idx k * y k) := by
  have hperm := sumFin_perm
    (fun k : Fin (m + 1) => wRMD (R := R) m idx k * y k)
    (Perm.insertEquiv idx 0)
  rw [← hperm]
  apply sumFin_congr; intro k; congr 1
  change natCast (m + 1 - k.val) = wRMD (R := R) m idx (Perm.insertPos idx 0 k)
  unfold wRMD
  let v := Perm.insertPos idx 0 k
  have hv : v.val = Perm.insertPosVal idx.val 0 k.val := rfl
  unfold Perm.insertPosVal at hv
  by_cases hidx : 0 < idx.val
  · rw [if_neg (by omega), if_pos hidx, if_neg (by omega)] at hv
    by_cases h0 : k.val = 0
    · rw [if_pos h0] at hv
      have heq : v = idx := Fin.ext hv
      rw [if_pos heq, h0]; simp
    · by_cases h1 : k.val ≤ idx.val
      · rw [if_neg h0, if_pos h1] at hv
        have hne : v ≠ idx := fun h => by have := congrArg Fin.val h; omega
        rw [if_neg hne, if_pos (by omega), hv]
        have hsub : m - (k.val - 1) = m + 1 - k.val := by have := k.isLt; omega
        rw [hsub]
      · rw [if_neg h0, if_neg h1] at hv
        have hne : v ≠ idx := fun h => by have := congrArg Fin.val h; omega
        rw [if_neg hne, if_neg (by omega), hv]
  · have hidx0 : idx.val = 0 := by omega
    rw [if_neg (by omega), if_neg hidx] at hv
    by_cases h0 : k.val = 0
    · have heq : v = idx := Fin.ext (by omega)
      rw [if_pos heq, h0]; simp
    · have hne : v ≠ idx := fun h => by have := congrArg Fin.val h; omega
      rw [if_neg hne, if_neg (by omega), hv]

theorem wRMD_monotone {m : Nat} (y : Fin (m + 1) → R)
    (hsort : ∀ a b : Fin (m + 1), a.val ≤ b.val → y a ≤ y b)
    (i j : Fin (m + 1)) (hij : i.val ≤ j.val) :
    sumFin (fun k : Fin (m + 1) => wRMD m i k * y k) ≤
    sumFin (fun k : Fin (m + 1) => wRMD m j k * y k) := by
  rw [weighted_sum_telescope (wRMD (R := R) m i) y,
      weighted_sum_telescope (wRMD (R := R) m j) y,
      sumFin_wRMD_total m i, sumFin_wRMD_total m j]
  apply add_le_add_left
  apply sumFin_le_sumFin; intro t
  have hδ : 0 ≤ y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩ :=
    sub_nonneg.mpr (hsort _ _ (by dsimp; omega))
  apply mul_le_mul_of_nonneg_right _ hδ
  rw [sumFin_wRMD_tail_nat m i t.val (by omega), sumFin_wRMD_tail_nat m j t.val (by omega)]
  let r := m - t.val
  by_cases h1 : t.val < i.val
  · rw [if_pos h1, if_pos (by omega)]; exact le_refl _
  · by_cases h2 : t.val < j.val
    · rw [if_neg h1, if_pos h2]
      apply natCast_le_natCast
      have h1' := nat_two_mul_tri (m - t.val)
      have h2' := nat_two_mul_tri_prev (m - t.val)
      have h3' : (m - t.val) * ((m - t.val) + 1) ≤ 2 * (m + 1) + (m - t.val) * ((m - t.val) - 1) := by
        have hrm : m - t.val ≤ m := Nat.sub_le m t.val
        cases h : m - t.val with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
      omega
    · rw [if_neg h1, if_neg h2]; exact le_refl _

theorem wRMD_ge_base {m : Nat} (y : Fin (m + 1) → R)
    (hsort : ∀ a b : Fin (m + 1), a.val ≤ b.val → y a ≤ y b)
    (idx : Fin (m + 1)) :
    natCast ((m + 1) * (m + 2) / 2) * y 0 ≤
    sumFin (fun k : Fin (m + 1) => wRMD m idx k * y k) := by
  rw [weighted_sum_telescope (wRMD (R := R) m idx) y, sumFin_wRMD_total m idx]
  have hnonneg : 0 ≤ sumFin (fun t : Fin m =>
      sumFin (fun k : Fin (m + 1) => if t.val < k.val then wRMD (R := R) m idx k else 0) *
      (y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩)) := by
    apply sumFin_nonneg; intro t
    apply mul_nonneg
    · rw [sumFin_wRMD_tail_nat m idx t.val (by omega)]; split <;> exact natCast_nonneg _
    · exact sub_nonneg.mpr (hsort _ _ (by dsimp; omega))
  have := add_le_add_left hnonneg (natCast ((m + 1) * (m + 2) / 2) * y 0)
  rwa [add_zero] at this

/-- **Theorem 4A (Reverse-Dominance Tight Local-Optimum Bound, all `n ≥ 2`).**
    For any `n = m + 1 ≥ 2`, any reverse-dominant instance (`min b ≥ max a`) with positive durations
    `a_j, b_j > 0` over any `LinearOrderedCommRing R` (e.g. ℝ, ℚ, ℤ), any makespan-preserving
    insertion-local minimum `π`, and any makespan-optimal schedule `π_opt`:
    `natCast ((n^2 - n + 1) - (2n - 1)) * (natCast n * inst.a (π 0)) ≤ (n^2 - n + 1) * F(π_opt) - (2n - 1) * F(π)`.
    For `n ≥ 3`, the left-hand side is strictly positive, yielding `(2n - 1) * F(π) < (n^2 - n + 1) * F(π_opt)`
    (equivalently `F(π) / F(π_opt) < (n^2 - n + 1) / (2n - 1)` in any ordered field). -/
theorem theorem4A_rmd_bound {m : Nat} (hm : 1 ≤ m) (inst : FlowShop R (m + 1))
    (hRMD : isRMD inst)
    (hb : ∀ j : Fin (m + 1), 0 < inst.b j)
    (π π_opt : Perm (m + 1))
    (hloc : isInsertLocalMin inst π)
    (hopt : isMakespanOptimal inst π_opt) :
    natCast ((m + 1) * (m + 1) - (m + 1) + 1 - (2 * (m + 1) - 1)) * (natCast (m + 1) * inst.a (π 0)) ≤
      natCast ((m + 1) * (m + 1) - (m + 1) + 1) * totalFlow inst π_opt -
      natCast (2 * (m + 1) - 1) * totalFlow inst π := by
  let n := m + 1
  have hn2 : 2 ≤ n := by omega
  let A_c : Nat := n * n - n + 1
  let B_c : Nat := 2 * n - 1
  have hBA : B_c ≤ A_c := by
    have hnd : n = (n - 2) + 2 := (Nat.sub_add_cancel hn2).symm
    dsimp [A_c, B_c]; rw [hnd]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  rw [rmd_totalFlow inst hRMD π, rmd_totalFlow inst hRMD π_opt]
  -- Since both π and π_opt are makespan-optimal, inst.a (π 0) = inst.a (π_opt 0) =: a_min > 0!
  have ha_eq : inst.a (π_opt 0) = inst.a (π 0) :=
    le_antisymm ((rmd_makespanOptimal_iff inst hRMD π_opt).mp hopt (π 0))
                ((rmd_makespanOptimal_iff inst hRMD π).mp hloc.1 (π_opt 0))
  rw [ha_eq]
  let a0 := inst.a (π 0)
  let S_loc := sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (π k))
  let S_opt := sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (π_opt k))
  -- Construct sorted array `y` of all `m + 1` values of `inst.b` by inserting `B1 = b(π 0)` into `π`'s sorted suffix
  let x : Fin m → R := fun i => inst.b (π i.succ)
  let B1 : R := inst.b (π 0)
  have hx_sorted : ∀ a b : Fin m, a.val ≤ b.val → x a ≤ x b :=
    rmd_localMin_suffix_sorted inst hRMD π hloc
  let q : Fin (m + 1) := insertSortedSlot x B1
  let τ_y : Perm (m + 1) := π.comp (Perm.insertEquiv 0 q)
  let y : Fin (m + 1) → R := fun k => inst.b (τ_y k)
  have hy_val : ∀ k : Fin (m + 1),
      y k = if hk1 : k.val < q.val then x ⟨k.val, by have := q.isLt; omega⟩
            else if hk2 : k.val = q.val then B1
            else x ⟨k.val - 1, by have := k.isLt; omega⟩ := by
    intro k
    change inst.b (π (Perm.insertPos 0 q k)) = _
    by_cases hq0 : 0 < q.val
    · have hp : Perm.insertPosVal 0 q.val k.val =
          if k.val < q.val then k.val + 1
          else if k.val = q.val then 0
          else k.val := by
        unfold Perm.insertPosVal
        rw [if_pos hq0, if_neg (by omega)]
      by_cases h1 : k.val < q.val
      · rw [dif_pos h1]; congr 2; apply Fin.ext
        change Perm.insertPosVal 0 q.val k.val = k.val + 1; rw [hp, if_pos h1]
      · rw [dif_neg h1]
        by_cases h2 : k.val = q.val
        · rw [dif_pos h2]; congr 2; apply Fin.ext
          change Perm.insertPosVal 0 q.val k.val = 0; rw [hp, if_neg h1, if_pos h2]
        · rw [dif_neg h2]; congr 2; apply Fin.ext
          change Perm.insertPosVal 0 q.val k.val = (k.val - 1) + 1
          rw [hp, if_neg h1, if_neg h2]; omega
    · have hqeq : q.val = 0 := by omega
      have hp : Perm.insertPosVal 0 q.val k.val = k.val := by
        unfold Perm.insertPosVal; rw [if_neg (by omega), if_neg (by omega)]
      have h1 : ¬(k.val < q.val) := by omega
      rw [dif_neg h1]
      by_cases h2 : k.val = q.val
      · rw [dif_pos h2]; congr 2; apply Fin.ext
        change Perm.insertPosVal 0 q.val k.val = 0; rw [hp]; omega
      · rw [dif_neg h2]; congr 2; apply Fin.ext
        change Perm.insertPosVal 0 q.val k.val = (k.val - 1) + 1; rw [hp]; omega
  have hy_sorted : ∀ a b : Fin (m + 1), a.val ≤ b.val → y a ≤ y b := by
    intro a b hab
    rw [hy_val a, hy_val b]
    by_cases ha1 : a.val < q.val
    · rw [dif_pos ha1]
      by_cases hb1 : b.val < q.val
      · rw [dif_pos hb1]; exact hx_sorted _ _ hab
      · rw [dif_neg hb1]
        by_cases hb2 : b.val = q.val
        · rw [dif_pos hb2]; exact insertSortedSlot_lt x B1 hx_sorted _ ha1
        · rw [dif_neg hb2]
          exact le_trans (insertSortedSlot_lt x B1 hx_sorted _ ha1)
            (insertSortedSlot_ge x B1 hx_sorted _ (by dsimp; omega))
    · rw [dif_neg ha1]
      have hb1 : ¬(b.val < q.val) := by omega
      rw [dif_neg hb1]
      by_cases ha2 : a.val = q.val
      · rw [dif_pos ha2]
        by_cases hb2 : b.val = q.val
        · rw [dif_pos hb2]; exact le_refl B1
        · rw [dif_neg hb2]; exact insertSortedSlot_ge x B1 hx_sorted _ (by dsimp; omega)
      · have hb2 : b.val ≠ q.val := by omega
        rw [dif_neg ha2, dif_neg hb2]
        exact hx_sorted _ _ (by dsimp; omega)
  have hS_loc : S_loc = sumFin (fun k : Fin (m + 1) => wRMD m q k * y k) := by
    rw [← weighted_eq_wRMD y q]
    apply sumFin_congr; intro k; congr 2
    change π k = π (Perm.insertPos 0 q (Perm.insertPos q 0 k))
    rw [Perm.insertPos_inv]
  -- Let e := π_opt 0 and i := τ_y.invFun e
  let e := π_opt 0
  let i : Fin (m + 1) := τ_y.invFun e
  have hi_eq : τ_y i = e := τ_y.right_inv e
  -- Show W(y, i) ≤ S_opt via rearrangement_sorted_le on the m-element suffix!
  have hW_le_Sopt : sumFin (fun k : Fin (m + 1) => wRMD m i k * y k) ≤ S_opt := by
    rw [← weighted_eq_wRMD y i]
    let σ_sorted : Perm (m + 1) := τ_y.comp (Perm.insertEquiv i 0)
    have hσ_0 : σ_sorted 0 = e := by
      change τ_y (Perm.insertPos i 0 0) = e
      have hv : Perm.insertPos i 0 0 = i := by
        apply Fin.ext; change Perm.insertPosVal i.val 0 0 = i.val
        unfold Perm.insertPosVal
        by_cases hi0 : 0 < i.val
        · rw [if_neg (by omega), if_pos hi0, if_neg (by omega), if_pos rfl]
        · have hi0' : i.val = 0 := by omega
          rw [if_neg (by omega), if_neg hi0, hi0']
      rw [hv, hi_eq]
    have hσ_suf_sorted : ∀ a b : Fin m, a.val ≤ b.val →
        inst.b (σ_sorted a.succ) ≤ inst.b (σ_sorted b.succ) := by
      intro a b hab
      apply hy_sorted
      change Perm.insertPosVal i.val 0 (a.val + 1) ≤ Perm.insertPosVal i.val 0 (b.val + 1)
      unfold Perm.insertPosVal
      repeat (first | split | omega)
    let ρ : Perm (m + 1) := π_opt.symm.comp σ_sorted
    have hρ_0 : ρ 0 = 0 := by
      change π_opt.invFun (σ_sorted 0) = 0
      rw [hσ_0]; exact π_opt.left_inv 0
    have hρ_pos : ∀ k : Fin m, 0 < (ρ k.succ).val := by
      intro k
      have hne : ρ k.succ ≠ 0 := fun heq => by
        have h1 := ρ.injective (heq.trans hρ_0.symm)
        have h2 := congrArg Fin.val h1; simp at h2
      have : (ρ k.succ).val ≠ 0 := fun h => hne (Fin.ext h)
      omega
    have hρ_inv_pos : ∀ k : Fin m, 0 < (ρ.invFun k.succ).val := by
      intro k
      have hne : ρ.invFun k.succ ≠ 0 := fun heq => by
        have h1 := congrArg ρ heq; rw [ρ.right_inv, hρ_0] at h1
        have h2 := congrArg Fin.val h1; simp at h2
      have : (ρ.invFun k.succ).val ≠ 0 := fun h => hne (Fin.ext h)
      omega
    let τ_suf : Perm m := {
      toFun := fun k => ⟨(ρ k.succ).val - 1, by have := (ρ k.succ).isLt; have := hρ_pos k; omega⟩
      invFun := fun k => ⟨(ρ.invFun k.succ).val - 1, by have := (ρ.invFun k.succ).isLt; have := hρ_inv_pos k; omega⟩
      left_inv := fun k => by
        apply Fin.ext; dsimp
        have h1 : (⟨(ρ k.succ).val - 1 + 1, by have := (ρ k.succ).isLt; have := hρ_pos k; omega⟩ : Fin (m + 1)) = ρ k.succ := by
          apply Fin.ext; dsimp; have := hρ_pos k; omega
        change (ρ.invFun ⟨(ρ k.succ).val - 1 + 1, _⟩).val - 1 = k.val
        rw [h1, ρ.left_inv]; simp
      right_inv := fun k => by
        apply Fin.ext; dsimp
        have h1 : (⟨(ρ.invFun k.succ).val - 1 + 1, by have := (ρ.invFun k.succ).isLt; have := hρ_inv_pos k; omega⟩ : Fin (m + 1)) = ρ.invFun k.succ := by
          apply Fin.ext; dsimp; have := hρ_inv_pos k; omega
        change (ρ ⟨(ρ.invFun k.succ).val - 1 + 1, _⟩).val - 1 = k.val
        rw [h1, ρ.right_inv]; simp
    }
    have hτ_eq : ∀ k : Fin m, inst.b (π_opt (τ_suf k).succ) = inst.b (σ_sorted k.succ) := by
      intro k
      have hc : (τ_suf k).succ = ρ k.succ := by
        apply Fin.ext; dsimp [τ_suf]; have := hρ_pos k; omega
      rw [hc]; change inst.b (π_opt (π_opt.invFun (σ_sorted k.succ))) = _
      rw [π_opt.right_inv]
    have hrearr := rearrangement_sorted_le (fun k : Fin m => inst.b (π_opt k.succ)) τ_suf
      (fun a b hab => by dsimp only; rw [hτ_eq a, hτ_eq b]; exact hσ_suf_sorted a b hab)
    change sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (σ_sorted k)) ≤
        sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (π_opt k))
    rw [sumFin_succ_front (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (σ_sorted k)),
        sumFin_succ_front (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.b (π_opt k)), hσ_0]
    apply add_le_add_left
    have hpre_eq : sumFin (fun k : Fin m => natCast (m + 1 - k.succ.val) * inst.b (σ_sorted k.succ)) =
        sumFin (fun k : Fin m => natCast (m - k.val) * inst.b (π_opt (τ_suf k).succ)) := by
      apply sumFin_congr; intro k
      have hsub : m + 1 - k.succ.val = m - k.val := by simp
      rw [hsub, hτ_eq k]
    have hopt_eq : sumFin (fun k : Fin m => natCast (m + 1 - k.succ.val) * inst.b (π_opt k.succ)) =
        sumFin (fun k : Fin m => natCast (m - k.val) * inst.b (π_opt k.succ)) := by
      apply sumFin_congr; intro k
      have hsub : m + 1 - k.succ.val = m - k.val := by simp
      rw [hsub]
    rw [hpre_eq, hopt_eq]
    exact hrearr
  -- Prove: 0 ≤ A_c * S_opt - B_c * S_loc!
  have hS_ineq : 0 ≤ natCast A_c * S_opt - natCast B_c * S_loc := by
    by_cases hiq : i.val < q.val
    · -- Case 2: i < q. Local-min condition at p = i (position i.succ in π)!
      have him : i.val < m := by have := q.isLt; omega
      let p : Fin m := ⟨i.val, him⟩
      have hp_eq : π p.succ = e := by
        rw [← hi_eq]
        change π p.succ = π (Perm.insertPos 0 q i)
        congr 1; apply Fin.ext
        change i.val + 1 = Perm.insertPosVal 0 q.val i.val
        unfold Perm.insertPosVal
        rw [if_pos (by omega), if_neg (by omega), if_pos hiq]
      have helig_p : ∀ k : Fin (m + 1), inst.a (π p.succ) ≤ inst.a k := by
        rw [hp_eq]; exact (rmd_makespanOptimal_iff inst hRMD π_opt).mp hopt
      have hloc_p := rmd_localMin_insert_front inst hRMD π hloc p helig_p
      have hbp : inst.b (π p.succ) = y i := by rw [hp_eq, ← hi_eq]
      have hyq : y q = inst.b (π 0) := by rw [hy_val q, dif_neg (by omega), dif_pos rfl]
      have hsum_rel :
          sumFin (fun k : Fin (m + 1) => if k.val < p.succ.val then inst.b (π p.succ) - inst.b (π k) else 0) =
          sumFin (fun k : Fin (m + 1) => if k.val < i.val then y i - y k else 0) - (y q - y i) := by
        rw [sumFin_succ_front (fun k : Fin (m + 1) => if k.val < p.succ.val then inst.b (π p.succ) - inst.b (π k) else 0)]
        rw [if_pos (by simp [p]), hbp, ← hyq]
        have hsuf_eq : sumFin (fun k : Fin m => if k.succ.val < p.succ.val then y i - inst.b (π k.succ) else 0) =
            sumFin (fun k : Fin (m + 1) => if k.val < i.val then y i - y k else 0) := by
          rw [sumFin_succ (fun k : Fin (m + 1) => if k.val < i.val then y i - y k else 0)]
          rw [if_neg (by simp; omega), add_zero]
          apply sumFin_congr; intro k
          have hcond : (k.succ.val < p.succ.val) ↔ (k.castSucc.val < i.val) := by simp [p]
          by_cases hc : k.castSucc.val < i.val
          · rw [if_pos (hcond.mpr hc), if_pos hc]
            have hyk : y k.castSucc = inst.b (π k.succ) := by
              have hltq : k.castSucc.val < q.val := by simp at hc ⊢; omega
              rw [hy_val k.castSucc, dif_pos hltq]; rfl
            rw [hyk]
          · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
        rw [hsuf_eq]
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        rw [add_comm (y i + -y q), add_comm (y i) (-y q)]
      rw [hsum_rel, sub_nonneg] at hloc_p
      have hlc := rmd_sorted_layer_cake_bound hm y hy_sorted i q hiq hloc_p
      have hy0_nn : 0 ≤ y 0 := le_of_lt (hb (τ_y 0))
      have hbase_nn : 0 ≤ natCast (((m + 1) * (m + 1) - (m + 1) + 1 - (2 * (m + 1) - 1)) * ((m + 1) * (m + 2) / 2)) * y 0 :=
        mul_nonneg (natCast_nonneg _) hy0_nn
      have hA_le : natCast A_c * sumFin (fun k : Fin (m + 1) => wRMD m i k * y k) ≤ natCast A_c * S_opt :=
        mul_le_mul_of_nonneg_left hW_le_Sopt (natCast_nonneg A_c)
      have hfinal : natCast A_c * sumFin (fun k : Fin (m + 1) => wRMD m i k * y k) -
          natCast B_c * sumFin (fun k : Fin (m + 1) => wRMD m q k * y k) ≤
          natCast A_c * S_opt - natCast B_c * S_loc := by
        rw [hS_loc, sub_eq_add_neg, sub_eq_add_neg]
        exact add_le_add_right hA_le _
      exact le_trans hbase_nn (le_trans hlc hfinal)
    · -- Case 1: q ≤ i. Then S_loc = W(y, q) ≤ W(y, i) ≤ S_opt, so A_c * S_opt - B_c * S_loc ≥ (A_c - B_c) * S_loc ≥ 0!
      have hqi : q.val ≤ i.val := by omega
      have hloc_le_opt : S_loc ≤ S_opt := by
        rw [hS_loc]
        exact le_trans (wRMD_monotone y hy_sorted q i hqi) hW_le_Sopt
      have hS_nn : 0 ≤ S_loc := by
        apply sumFin_nonneg; intro k
        exact mul_nonneg (natCast_nonneg _) (le_of_lt (hb (π k)))
      have hA_le : natCast B_c * S_loc ≤ natCast A_c * S_opt :=
        le_trans (mul_le_mul_of_nonneg_right (natCast_le_natCast hBA) hS_nn)
                 (mul_le_mul_of_nonneg_left hloc_le_opt (natCast_nonneg A_c))
      exact sub_nonneg.mpr hA_le
  -- Combine the `a0` slack and `hS_ineq`:
  change natCast (A_c - B_c) * (natCast n * a0) ≤
    natCast A_c * (natCast n * a0 + S_opt) - natCast B_c * (natCast n * a0 + S_loc)
  rw [left_distrib, left_distrib]
  have hrearr : ∀ u1 u2 v1 v2 : R, (u1 + u2) - (v1 + v2) = (u1 - v1) + (u2 - v2) := by
    intro u1 u2 v1 v2; simp only [sub_eq_add_neg, neg_add]
    rw [add_assoc, ← add_assoc u2 (-v1) (-v2), add_comm u2 (-v1), add_assoc (-v1) u2 (-v2), ← add_assoc]
  rw [hrearr]
  have ha_diff : natCast A_c * (natCast n * a0) - natCast B_c * (natCast n * a0) =
      natCast (A_c - B_c) * (natCast n * a0) := by
    rw [← sub_mul]
    have hnat : B_c + (A_c - B_c) = A_c := Nat.add_sub_of_le hBA
    have hsub : (natCast A_c : R) - natCast B_c = natCast (A_c - B_c) := by
      have h1 : (natCast (B_c + (A_c - B_c)) : R) - natCast B_c = natCast (A_c - B_c) := by
        rw [natCast_add, add_comm, add_sub_cancel]
      rwa [hnat] at h1
    rw [hsub]
  rw [ha_diff]
  have := add_le_add_left hS_ineq (natCast (A_c - B_c) * (natCast n * a0))
  rwa [add_zero] at this

/-- Corollary of Theorem 4A: strict inequality `(2n - 1) * F(π) < (n^2 - n + 1) * F(π_opt)` for all `n ≥ 3`. -/
theorem theorem4A_rmd_strict {m : Nat} (hm : 2 ≤ m) (inst : FlowShop R (m + 1))
    (hRMD : isRMD inst)
    (ha : ∀ j : Fin (m + 1), 0 < inst.a j)
    (hb : ∀ j : Fin (m + 1), 0 < inst.b j)
    (π π_opt : Perm (m + 1))
    (hloc : isInsertLocalMin inst π)
    (hopt : isMakespanOptimal inst π_opt) :
    natCast (2 * (m + 1) - 1) * totalFlow inst π <
      natCast ((m + 1) * (m + 1) - (m + 1) + 1) * totalFlow inst π_opt := by
  have hbound := theorem4A_rmd_bound (by omega) inst hRMD hb π π_opt hloc hopt
  have hdiff_pos : 0 < (m + 1) * (m + 1) - (m + 1) + 1 - (2 * (m + 1) - 1) := by
    have h1 : m = (m - 2) + 2 := (Nat.sub_add_cancel hm).symm
    rw [h1]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  have hpos : (0 : R) < natCast ((m + 1) * (m + 1) - (m + 1) + 1 - (2 * (m + 1) - 1)) * (natCast (m + 1) * inst.a (π 0)) :=
    mul_pos_nat hdiff_pos (mul_pos_nat (Nat.succ_pos m) (ha (π 0)))
  exact sub_pos.mp (lt_of_lt_of_le hpos hbound)

end RMD

end FlowshopBounds
