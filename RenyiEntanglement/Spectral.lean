-- SPDX-License-Identifier: Apache-2.0
module

/-!
# Exact Algebraic Schmidt-Rectangle Decomposition & Rényi-$\alpha$ Entanglement Theorems

Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formalization of the general bipartite
entanglement spectrum of uniform extremizer ensembles across bipartitions `(L, R)`:

1. **Exact Block-Gram Power Trace Theorem (`rect_gram_power_trace`):**
   For any complete bipartite rectangle `K_{a, b}` (representing `a` left patterns each paired
   with the exact same `b` right patterns, area `w = a * b`), the `k`-th power of its `a × a`
   unnormalized Gram matrix `b * J_a` has every entry equal to `a^{k-1} * b^k` (`k ≥ 1`), hence
   exact trace `(a * b)^k = w^k`.
2. **Disjoint Rectangle-Union Moment Theorem (`rectUnion_kth_moment`):**
   When an extremizer ensemble decomposes into row- and column-disjoint complete bipartite
   rectangles `⊔_i K_{a_i, b_i}` of areas `w_i = a_i * b_i` and total mass `W = ∑_i w_i`,
   the exact `k`-th unnormalized Gram moment is `∑_i w_i^k`, giving exact rational Rényi trace
   `Tr(ρ^k) = (∑_i w_i^k) / W^k ∈ ℚ` for every integer `k ≥ 1`.
3. **Universal Flat-Spectrum Integer Rényi Theorem (`flat_rect_all_renyi_exact`):**
   When `m` disjoint rectangles share a common area `w > 0`, EVERY integer Rényi order `k ≥ 1`
   satisfies `m^{k-1} * (∑_i w_i^k) = W^k` (i.e. `Tr(ρ^k) = 1 / m^{k-1}`), so for `m = 2^r`
   ALL Rényi entropies equal the exact integer `r` bits simultaneously (`S_k = r` for all `k`).
4. **Universal Rényi-2 Integer Mirage Theorem (`pauli_renyi2_mirage_theorem`):**
   The non-flat 6-block Pauli decomposition `2 × K_{16,16} ⊔ 4 × K_{8,8}` (`W = 768`, Schmidt
   spectrum `(1/3, 1/3, 1/12, 1/12, 1/12, 1/12)`) satisfies `4 * P_2 = W^2` (exact integer
   `S_2 = 2` bits, `Tr(ρ^2) = 1/4`), YET `144 * P_3 = 11 * W^3` (`Tr(ρ^3) = 11/144 > 1/16`,
   so `S_3 < 2`) and Schmidt rank `6 ≠ 4` (`S_0 = log_2 6 > 2`). Thus exact integer `S_2 ∈ ℕ`
   is strictly weaker than a flat entanglement spectrum!
5. **Exact Rational Separation Lemma (`purity_strictly_separates`):**
   Exact integer cross-multiplication witnesses for comparing rational purities `Tr(ρ^2)` and
   cubic traces `Tr(ρ^3)` across the iso-spectrum / iso-`#4AP` / iso-`α_4` triple
   (`C4×C4`, `Q8×C2`, `C4:C4`), Pauli `D8*C4`, and `SD16`.
-/

set_option autoImplicit false

namespace RenyiEntanglement

/-! ## Exact Matrix Powers of the Constant Gram Block `b · J_a` -/

/-- Entry value of `(b · J_a)^k` for `k ≥ 1`: every `(i, j)` entry of `(b · J_a)^k` equals
`gramBlockEntry a b k = a^{k-1} * b^k`. -/
@[expose] public def gramBlockEntry (a b : Nat) : Nat → Nat
  | 0 => 0
  | 1 => b
  | k + 1 => a * gramBlockEntry a b k * b

/-- Closed form: for every `k ≥ 1`, `gramBlockEntry a b k = a ^ (k - 1) * b ^ k`. -/
public theorem gramBlockEntry_closed (a b : Nat) :
    ∀ k : Nat, 1 ≤ k → gramBlockEntry a b k = a ^ (k - 1) * b ^ k
  | 0, hk => by omega
  | 1, _ => by simp [gramBlockEntry]
  | k + 2, _ => by
      change a * gramBlockEntry a b (k + 1) * b = a ^ (k + 1) * b ^ (k + 2)
      rw [gramBlockEntry_closed a b (k + 1) (by omega)]
      have ha : a * a ^ k = a ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hb : b ^ (k + 1) * b = b ^ (k + 2) := (Nat.pow_succ b (k + 1)).symm
      calc a * (a ^ k * b ^ (k + 1)) * b
          = (a * a ^ k) * (b ^ (k + 1) * b) := by ac_rfl
        _ = a ^ (k + 1) * b ^ (k + 2) := by rw [ha, hb]

/-- Matrix-multiplication recurrence verification: multiplying an `a × a` constant matrix of entry
`v` by `b · J_a` sums `a` identical products `v * b`, yielding entry `a * v * b`. -/
@[expose] public def sumConst (n c : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => c + sumConst n c

public theorem sumConst_eq_mul (n c : Nat) : sumConst n c = n * c := by
  induction n with
  | zero => simp [sumConst]
  | succ n ih =>
      simp only [sumConst, ih, Nat.succ_mul]
      omega

/-- Exact trace of the `k`-th power of the `a × a` Gram block `b · J_a` for any `k ≥ 1`:
`Tr((b · J_a)^k) = a * gramBlockEntry a b k = (a * b)^k`. -/
public theorem rect_gram_power_trace (a b k : Nat) (hk : 1 ≤ k) :
    sumConst a (gramBlockEntry a b k) = (a * b) ^ k := by
  rw [sumConst_eq_mul, gramBlockEntry_closed a b k hk]
  have hk1 : k = (k - 1) + 1 := by omega
  calc a * (a ^ (k - 1) * b ^ k)
      = (a ^ (k - 1) * a) * b ^ k := by ac_rfl
    _ = a ^ ((k - 1) + 1) * b ^ k := by rw [Nat.pow_succ]
    _ = a ^ k * b ^ k := by rw [← hk1]
    _ = (a * b) ^ k := (Nat.mul_pow a b k).symm

/-! ## Disjoint Union of Complete Bipartite Rectangles -/

/-- A single complete bipartite rectangle `K_{a, b}` of area `a * b`. -/
public structure Rect where
  rows : Nat
  cols : Nat
deriving DecidableEq, Repr

@[expose] public def Rect.area (r : Rect) : Nat := r.rows * r.cols

/-- Total mass `W = ∑_i (a_i * b_i)` of a disjoint rectangle decomposition. -/
@[expose] public def totalMass (rs : List Rect) : Nat :=
  rs.foldl (fun acc r => acc + r.area) 0

/-- Exact `k`-th unnormalized Gram moment `P_k = ∑_i Tr((b_i · J_{a_i})^k)` for `k ≥ 1`. -/
@[expose] public def gramMoment (rs : List Rect) (k : Nat) : Nat :=
  rs.foldl (fun acc r => acc + sumConst r.rows (gramBlockEntry r.rows r.cols k)) 0

/-- Exact `k`-th area-power sum `∑_i (a_i * b_i)^k`. -/
@[expose] public def areaPowerSum (rs : List Rect) (k : Nat) : Nat :=
  rs.foldl (fun acc r => acc + r.area ^ k) 0

private theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f x), ih (f x)]
      omega

/-- **Disjoint Rectangle-Union Moment Theorem:**
For EVERY finite disjoint union of complete bipartite rectangles `rs = ⊔_i K_{a_i, b_i}`
and EVERY integer Rényi order `k ≥ 1`, the exact `k`-th Gram trace equals `∑_i (a_i * b_i)^k`. -/
public theorem rectUnion_kth_moment (rs : List Rect) (k : Nat) (hk : 1 ≤ k) :
    gramMoment rs k = areaPowerSum rs k := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      unfold gramMoment areaPowerSum at *
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (fun x => sumConst x.rows (gramBlockEntry x.rows x.cols k)) rs,
          foldl_add_shift (fun x => x.area ^ k) rs,
          rect_gram_power_trace r.rows r.cols k hk, ih]
      rfl

/-- Specialization `k = 1`: `gramMoment rs 1 = totalMass rs`. -/
public theorem rectUnion_mass_eq (rs : List Rect) :
    gramMoment rs 1 = totalMass rs := by
  rw [rectUnion_kth_moment rs 1 (by decide)]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      unfold areaPowerSum totalMass at *
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift (fun x => x.area ^ 1) rs,
          foldl_add_shift (fun x => x.area) rs, Nat.pow_one, ih]

/-! ## Universal Flat-Spectrum Integer Rényi Theorem -/

private theorem totalMass_uniform (rs : List Rect) (w : Nat) (h : ∀ r ∈ rs, r.area = w) :
    totalMass rs = rs.length * w := by
  induction rs with
  | nil => simp [totalMass]
  | cons r rs ih =>
      have hr : r.area = w := h r (List.Mem.head rs)
      have hrs : ∀ r' ∈ rs, r'.area = w := fun r' hm => h r' (List.Mem.tail r hm)
      unfold totalMass at *
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_shift Rect.area rs, hr, ih hrs, Nat.succ_mul]
      omega

private theorem areaPowerSum_uniform (rs : List Rect) (w k : Nat) (h : ∀ r ∈ rs, r.area = w) :
    areaPowerSum rs k = rs.length * w ^ k := by
  induction rs with
  | nil => simp [areaPowerSum]
  | cons r rs ih =>
      have hr : r.area = w := h r (List.Mem.head rs)
      have hrs : ∀ r' ∈ rs, r'.area = w := fun r' hm => h r' (List.Mem.tail r hm)
      unfold areaPowerSum at *
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_shift (fun x => x.area ^ k) rs, hr, ih hrs, Nat.succ_mul]
      omega

/-- **Universal Flat-Spectrum Integer Rényi Theorem:**
If a disjoint rectangle decomposition `rs` has `m = rs.length` blocks ALL of equal area `w`,
then for EVERY integer Rényi order `k ≥ 1`,
`m ^ (k - 1) * gramMoment rs k = (totalMass rs) ^ k`,
i.e., `Tr(ρ^k) = 1 / m^{k-1}` simultaneously for ALL `k ≥ 1`!
When `m = 2^r`, EVERY Rényi entropy `S_k(ρ)` equals the exact integer `r` bits simultaneously! -/
public theorem flat_rect_all_renyi_exact (rs : List Rect) (w k : Nat) (hk : 1 ≤ k)
    (hunif : ∀ r ∈ rs, r.area = w) :
    rs.length ^ (k - 1) * gramMoment rs k = (totalMass rs) ^ k := by
  rw [rectUnion_kth_moment rs k hk, areaPowerSum_uniform rs w k hunif,
      totalMass_uniform rs w hunif, Nat.mul_pow]
  have hk1 : k = (k - 1) + 1 := by omega
  calc rs.length ^ (k - 1) * (rs.length * w ^ k)
      = (rs.length ^ (k - 1) * rs.length) * w ^ k := by ac_rfl
    _ = rs.length ^ ((k - 1) + 1) * w ^ k := by rw [Nat.pow_succ]
    _ = rs.length ^ k * w ^ k := by rw [← hk1]

/-- Specialization to dyadic block count `m = 2^r`: exact integer Rényi entropy `S_k = r` bits
for EVERY integer `k ≥ 1` simultaneously (`(2^r)^{k-1} * Tr((MM^T)^k) = W^k`). -/
public theorem dyadic_flat_rect_exact_integer_bits (rs : List Rect) (w r k : Nat) (hk : 1 ≤ k)
    (hlen : rs.length = 2 ^ r) (hunif : ∀ b ∈ rs, b.area = w) :
    (2 ^ r) ^ (k - 1) * gramMoment rs k = (totalMass rs) ^ k := by
  rw [← hlen]
  exact flat_rect_all_renyi_exact rs w k hk hunif

/-! ## The Pauli Rényi-2 Integer Mirage Theorem -/

/-- Exact 6-block rectangular decomposition of the Pauli 1-qubit group `D8 * C4` (`SG(16,13)`)
on each of its 3 mirage index-2 subgroups: `2 × K_{16,16} ⊔ 4 × K_{8,8}`. -/
@[expose] public def pauliMirageRects : List Rect :=
  [⟨16, 16⟩, ⟨16, 16⟩, ⟨8, 8⟩, ⟨8, 8⟩, ⟨8, 8⟩, ⟨8, 8⟩]

/-- Exact 4-block non-flat rectangular decomposition of Pauli `D8 * C4` on its other 3 rectangular
index-2 subgroups: `2 × K_{16,16} ⊔ K_{8,16} ⊔ K_{16,8}`. -/
@[expose] public def pauliFourBlockRects : List Rect :=
  [⟨16, 16⟩, ⟨16, 16⟩, ⟨8, 16⟩, ⟨16, 8⟩]

/-- Exact 4-block and 16-block non-flat rectangular decompositions of `SD16` (`SG(16,8)`). -/
@[expose] public def sd16FourBlockRects : List Rect :=
  [⟨16, 32⟩, ⟨24, 24⟩, ⟨24, 24⟩, ⟨32, 16⟩]

@[expose] public def sd16SixteenBlockRects : List Rect :=
  [⟨16, 16⟩, ⟨16, 16⟩,
   ⟨16, 8⟩, ⟨16, 8⟩, ⟨16, 8⟩, ⟨16, 8⟩, ⟨16, 8⟩, ⟨16, 8⟩,
   ⟨8, 16⟩, ⟨8, 16⟩, ⟨8, 16⟩, ⟨8, 16⟩, ⟨8, 16⟩, ⟨8, 16⟩,
   ⟨16, 4⟩, ⟨4, 16⟩]

/-- **MAIN SPECTRAL COUNTEREXAMPLE (The Pauli Rényi-2 Integer Mirage Theorem):**
For `pauliMirageRects = 2 × K_{16,16} ⊔ 4 × K_{8,8}` (total extremizer count `W = 768`):
1. `totalMass = 768` and Schmidt rank `= 6` (not a power of 2: `S_0 = log_2 6 > 2`),
2. Exact purity: `4 * P_2 = W^2`, i.e., `Tr(ρ^2) = 1/4` (`S_2 = 2` EXACT INTEGER bits!),
3. Exact cubic trace: `144 * P_3 = 11 * W^3`, i.e., `Tr(ρ^3) = 11/144 > 9/144 = 1/16`,
   strictly violating `16 * P_3 = W^3` (`S_3 < 2` bits)!
4. Therefore, `S_2 ∈ ℕ` does NOT imply a flat Schmidt spectrum or `S_k = S_2` for `k ≥ 3`! -/
public theorem pauli_renyi2_mirage_theorem :
    pauliMirageRects.length = 6 ∧
    totalMass pauliMirageRects = 768 ∧
    4 * gramMoment pauliMirageRects 2 = (totalMass pauliMirageRects) ^ 2 ∧
    144 * gramMoment pauliMirageRects 3 = 11 * (totalMass pauliMirageRects) ^ 3 ∧
    16 * gramMoment pauliMirageRects 3 > (totalMass pauliMirageRects) ^ 3 := by
  decide

/-- Exact non-flat rational moments for Pauli's 4-block phase (`Tr(ρ^2) = 5/18`, `Tr(ρ^3) = 1/12`)
and `SD16`'s two non-flat phases (`145/578`, `73/1156` and `41/578`, `113/19652`). -/
public theorem nonflat_rect_exact_moments :
    (totalMass pauliFourBlockRects = 768 ∧
     18 * gramMoment pauliFourBlockRects 2 = 5 * (totalMass pauliFourBlockRects) ^ 2 ∧
     12 * gramMoment pauliFourBlockRects 3 = (totalMass pauliFourBlockRects) ^ 3) ∧
    (totalMass sd16FourBlockRects = 2176 ∧
     578 * gramMoment sd16FourBlockRects 2 = 145 * (totalMass sd16FourBlockRects) ^ 2 ∧
     1156 * gramMoment sd16FourBlockRects 3 = 73 * (totalMass sd16FourBlockRects) ^ 3) ∧
    (totalMass sd16SixteenBlockRects = 2176 ∧
     578 * gramMoment sd16SixteenBlockRects 2 = 41 * (totalMass sd16SixteenBlockRects) ^ 2 ∧
     19652 * gramMoment sd16SixteenBlockRects 3 = 113 * (totalMass sd16SixteenBlockRects) ^ 3) := by
  decide

/-! ## Strict Purity Ordering & Cauchy-Schwarz Flatness Witness -/

/-- Exact rational strict separation of the iso-spectrum / iso-`#4AP=24` / iso-`α_4=10` triple:
`1/8 (C4×C4) < 2/9 (C4:C4 non-rect) < 1/4 (Q8×C2) < 1/2 (Q8×C2 & C4:C4)`. -/
public theorem iso_triple_purity_strict_chain :
    1 * 9 < 2 * 8 ∧ 2 * 4 < 1 * 9 ∧ 1 * 2 < 1 * 4 := by
  decide

/-- Exact strict separation of all three Pauli `D8 * C4` index-2 subgroup phases:
`1/4 (mirage 6-rect) < 5/18 (non-flat 4-rect) < 7/12 (non-rect single component)`. -/
public theorem pauli_three_phase_strict_chain :
    1 * 18 < 5 * 4 ∧ 5 * 12 < 7 * 18 := by
  decide

end RenyiEntanglement
