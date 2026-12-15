-- SPDX-License-Identifier: Apache-2.0
module

/-!
# Complete Catalog of All 14 Groups of Order 16 (`SG(16,1)`..`SG(16,14)`) & Exact Coset Enumerators

Zero-Mathlib, zero-`Classical.choice`, zero-`native_decide` Lean 4.35.0 definitions of all 14
isomorphism classes of groups of order `16`, written strictly with kernel-primitive integer
arithmetic (`+`, `-`, `*`, `/`, `%`, `Nat.gcd` — zero unary `Nat.bitwise` reduction overhead!).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace RenyiEntanglement.Order16

/-- Canonical enumeration of all 14 groups of order 16. -/
public inductive Group16 where
  | C16       -- SG(16,1)   Abelian
  | C4xC4     -- SG(16,2)   Abelian
  | C8xC2     -- SG(16,5)   Abelian
  | C4xC2xC2  -- SG(16,10)  Abelian
  | C2_4      -- SG(16,14)  Abelian
  | D16       -- SG(16,7)   Non-abelian
  | SD16      -- SG(16,8)   Non-abelian
  | M16       -- SG(16,6)   Non-abelian
  | Q16       -- SG(16,9)   Non-abelian
  | C4_C4     -- SG(16,4)   Non-abelian  C4 ⋊ C4
  | D8xC2     -- SG(16,11)  Non-abelian
  | Q8xC2     -- SG(16,12)  Non-abelian
  | Pauli     -- SG(16,13)  Non-abelian  D8 * C4 (1-qubit Pauli group)
  | SG16_3    -- SG(16,3)   Non-abelian  (C4 × C2) ⋊ C2
deriving DecidableEq, Repr

@[expose] public def allGroups16 : List Group16 :=
  [.C16, .C4xC4, .C8xC2, .C4xC2xC2, .C2_4,
   .D16, .SD16, .M16, .Q16, .C4_C4, .D8xC2, .Q8xC2, .Pauli, .SG16_3]

/-- Fast kernel-primitive power of 2 for `i < 16`. -/
@[expose] public def pow2 (i : Nat) : Nat :=
  match i with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | 12 => 4096 | 13 => 8192 | 14 => 16384 | 15 => 32768
  | k => 2 ^ k

/-- Fast kernel-primitive bit test `bit i m = true` iff bit `i` of `m` is `1`. -/
@[expose] public def hasBit (m i : Nat) : Bool :=
  (m / pow2 i) % 2 == 1

/-- Fast kernel-primitive bit insertion on `Nat` masks. -/
@[expose] public def setBit (m i : Nat) : Nat :=
  if hasBit m i then m else m + pow2 i

/-- Kernel-primitive 4-bit XOR on `{0, ..., 15}`. -/
@[expose] public def xor4 (a b : Nat) : Nat :=
  ((a + b) % 2) +
  2 * (((a / 2) + (b / 2)) % 2) +
  4 * (((a / 4) + (b / 4)) % 2) +
  8 * (((a / 8) + (b / 8)) % 2)

@[expose] public def mulD8 (a b : Nat) : Nat :=
  let x1 := a % 4; let y1 := a / 4
  let x2 := b % 4; let y2 := b / 4
  let act := if y1 == 1 then (4 - x2) % 4 else x2
  (x1 + act) % 4 + 4 * ((y1 + y2) % 2)

@[expose] public def mulQ8 (a b : Nat) : Nat :=
  let x1 := a % 4; let y1 := a / 4
  let x2 := b % 4; let y2 := b / 4
  if y1 == 0 then
    (x1 + x2) % 4 + 4 * y2
  else
    (x1 + (4 - x2) + (if y2 == 1 then 2 else 0)) % 4 + 4 * ((1 + y2) % 2)

/-- Exact multiplication law on `{0, ..., 15}` (identity `0`) for each of the 14 order-16 groups,
using 100% kernel-primitive integer arithmetic (`+`, `-`, `*`, `/`, `%`). -/
@[expose] public def mulG (g : Group16) (a b : Nat) : Nat :=
  match g with
  | .C16 => (a + b) % 16
  | .C4xC4 => (((a / 4) + (b / 4)) % 4) * 4 + (((a % 4) + (b % 4)) % 4)
  | .C8xC2 => (((a / 2) + (b / 2)) % 8) * 2 + ((a + b) % 2)
  | .C4xC2xC2 =>
      (((a / 4) + (b / 4)) % 4) * 4 +
      ((((a / 2) + (b / 2)) % 2) * 2) +
      ((a + b) % 2)
  | .C2_4 => xor4 a b
  | .D16 =>
      let x1 := a % 8; let y1 := a / 8
      let x2 := b % 8; let y2 := b / 8
      let act := if y1 == 1 then (8 - x2) % 8 else x2
      (x1 + act) % 8 + 8 * ((y1 + y2) % 2)
  | .SD16 =>
      let x1 := a % 8; let y1 := a / 8
      let x2 := b % 8; let y2 := b / 8
      let act := if y1 == 1 then (3 * x2) % 8 else x2
      (x1 + act) % 8 + 8 * ((y1 + y2) % 2)
  | .M16 =>
      let x1 := a % 8; let y1 := a / 8
      let x2 := b % 8; let y2 := b / 8
      let act := if y1 == 1 then (5 * x2) % 8 else x2
      (x1 + act) % 8 + 8 * ((y1 + y2) % 2)
  | .Q16 =>
      let x1 := a % 8; let y1 := a / 8
      let x2 := b % 8; let y2 := b / 8
      if y1 == 0 then
        (x1 + x2) % 8 + 8 * y2
      else
        (x1 + (8 - x2) + (if y2 == 1 then 4 else 0)) % 8 + 8 * ((1 + y2) % 2)
  | .C4_C4 =>
      let x1 := a % 4; let y1 := a / 4
      let x2 := b % 4; let y2 := b / 4
      let act := if y1 % 2 == 1 then (4 - x2) % 4 else x2
      (x1 + act) % 4 + 4 * ((y1 + y2) % 4)
  | .D8xC2 => mulD8 (a / 2) (b / 2) * 2 + ((a + b) % 2)
  | .Q8xC2 => mulQ8 (a / 2) (b / 2) * 2 + ((a + b) % 2)
  | .Pauli =>
      let x1 := a / 8; let y1 := (a / 4) % 2; let z1 := a % 4
      let x2 := b / 8; let y2 := (b / 4) % 2; let z2 := b % 4
      ((x1 + x2) % 2) * 8 + ((y1 + y2) % 2) * 4 + ((z1 + z2 + 2 * y1 * x2) % 4)
  | .SG16_3 =>
      let a1 := a % 4; let b1 := (a / 4) % 2; let c1 := a / 8
      let a2 := b % 4; let b2 := (b / 4) % 2; let c2 := b / 8
      ((a1 + a2) % 4) + (((b1 + b2 + c1 * (a2 % 2)) % 2) * 4) + (((c1 + c2) % 2) * 8)

/-- Fast 0..15 universal quantifier without allocating lists. -/
@[expose] public def all16 (p : Nat → Bool) : Bool :=
  let rec go (i : Nat) : Bool :=
    match i with
    | 0 => true
    | i + 1 => p i && go i
  go 16

/-- Fast 0..15 existential quantifier without allocating lists. -/
@[expose] public def any16 (p : Nat → Bool) : Bool :=
  let rec go (i : Nat) : Bool :=
    match i with
    | 0 => false
    | i + 1 => p i || go i
  go 16

/-- Boolean verification of all finite group axioms on `{0, ..., 15}` (`4096` triples per group). -/
@[expose] public def isValidGroup16 (g : Group16) : Bool :=
  all16 (fun a =>
    mulG g 0 a == a && mulG g a 0 == a &&
    any16 (fun inv => mulG g a inv == 0 && mulG g inv a == 0) &&
    all16 (fun b =>
      let ab := mulG g a b
      ab < 16 &&
      all16 (fun c => mulG g ab c == mulG g a (mulG g b c))))

@[expose] public def isAbelian16 (g : Group16) : Bool :=
  all16 (fun a => all16 (fun b => mulG g a b == mulG g b a))

@[expose] public def elemOrder16 (g : Group16) (a : Nat) : Nat :=
  let rec go (fuel cur k : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | fuel + 1 => if cur == 0 then k else go fuel (mulG g cur a) (k + 1)
  go 16 a 1

@[expose] public def orderSpectrum16 (g : Group16) : Nat × Nat × Nat × Nat × Nat :=
  let os := (List.range 16).map (elemOrder16 g)
  (os.countP (· == 1), os.countP (· == 2), os.countP (· == 4),
   os.countP (· == 8), os.countP (· == 16))

@[expose] public def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSorted x ys

/-- Exact sorted list of bitmasks of ALL nontrivial right 4-APs `{a, a*d, a*d^2, a*d^3}` in `g`. -/
@[expose] public def extract4APMasks (g : Group16) : List Nat :=
  (List.range 16).foldl (fun acc a =>
    (List.range 15).foldl (fun acc2 d0 =>
      let d := d0 + 1
      let b := mulG g a d
      let c := mulG g b d
      let e := mulG g c d
      if a != b && a != c && a != e && b != c && b != e && c != e then
        let mask := pow2 a + pow2 b + pow2 c + pow2 e
        insertSorted mask acc2
      else acc2) acc) []

/-- Decode a 4-element bitmask into its 4 sorted vertex indices `(a, b, c, d)` for O(1) checking. -/
@[expose] public def maskToList16 (m : Nat) : List Nat :=
  (List.range 16).filter (hasBit m)

@[expose] public def popcount16 (m : Nat) : Nat :=
  (List.range 16).foldl (fun acc i => acc + (m / pow2 i) % 2) 0

/-- Check whether an 8-element bitmask `hm` containing `0` is a subgroup of `g`. -/
@[expose] public def isIndex2Subgroup (g : Group16) (hm : Nat) : Bool :=
  hasBit hm 0 && popcount16 hm == 8 &&
  all16 (fun a =>
    if hasBit hm a then
      all16 (fun b => if hasBit hm b then hasBit hm (mulG g a b) else true)
    else true)

/-- Verify `{0, 1, 2, 4, 8}` generates all of `g` under `mulG` (mask `1 + 2 + 4 + 16 + 256 = 279`). -/
@[expose] public def generatedBy1248 (g : Group16) : Bool :=
  let step (mask : Nat) : Nat :=
    (List.range 16).foldl (fun acc a =>
      if hasBit mask a then
        (List.range 16).foldl (fun acc2 b =>
          if hasBit mask b then setBit acc2 (mulG g a b) else acc2) acc
      else acc) mask
  step (step (step 279)) == 65535

/-- Given a 4-bit assignment `bits ∈ 1..15` on `{1, 2, 4, 8}`, propagate uniquely to a homomorphism
`χ : G → Z/2Z` and return its kernel bitmask `H = {x | χ(x) = 0}` if consistent and nontrivial. -/
@[expose] public def index2FromBits (g : Group16) (bits : Nat) : Option Nat :=
  let initKnown : Nat := 279
  let initVal : Nat :=
    (bits % 2) * 2 +
    ((bits / 2) % 2) * 4 +
    ((bits / 4) % 2) * 16 +
    ((bits / 8) % 2) * 256
  let propagate (st : Nat × Nat) : Nat × Nat :=
    (List.range 16).foldl (fun (k, v) a =>
      if hasBit k a then
        let va := (v / pow2 a) % 2
        (List.range 16).foldl (fun (k2, v2) b =>
          if hasBit k b then
            let p := mulG g a b
            if !hasBit k2 p then
              let vp := (va + (v / pow2 b) % 2) % 2
              (k2 + pow2 p, v2 + vp * pow2 p)
            else (k2, v2)
          else (k2, v2)) (k, v)
      else (k, v)) st
  let (k1, v1) := propagate (initKnown, initVal)
  let (k2, v2) := propagate (k1, v1)
  let (k3, v3) := propagate (k2, v2)
  if k3 == 65535 && v3 != 0 then
    let isHom := all16 (fun a =>
      let va := (v3 / pow2 a) % 2
      all16 (fun b =>
        let vb := (v3 / pow2 b) % 2
        ((v3 / pow2 (mulG g a b)) % 2) == ((va + vb) % 2)))
    if isHom then some (65535 - v3) else none
  else none

/-- Complete deduplicated list of ALL index-2 subgroups of `g`. -/
@[expose] public def allIndex2Subgroups (g : Group16) : List Nat :=
  (List.range 15).foldl (fun acc b0 =>
    match index2FromBits g (b0 + 1) with
    | some hm => insertSorted hm acc
    | none => acc) []

@[expose] public def checkIndex2Exact (g : Group16) : Bool :=
  generatedBy1248 g && (allIndex2Subgroups g).all (isIndex2Subgroup g)

/-! ## Fast Kernel-Primitive 4-AP-Free Coset Enumerators -/

/-- A 4-AP represented by its 4 vertex powers of 2 `(pa, pb, pc, pd)` for O(1) kernel containment test. -/
public structure AP4 where
  pa : Nat
  pb : Nat
  pc : Nat
  pd : Nat
deriving DecidableEq

@[expose] public def maskToAP4 (am : Nat) : AP4 :=
  match maskToList16 am with
  | [a, b, c, d] => ⟨pow2 a, pow2 b, pow2 c, pow2 d⟩
  | _ => ⟨1, 1, 1, 1⟩

/-- Check whether `m` contains all 4 vertices of `ap` using pure O(1) GMP `/`, `%`. -/
@[expose] public def containsAP4 (m : Nat) (ap : AP4) : Bool :=
  (m / ap.pa) % 2 == 1 &&
  (m / ap.pb) % 2 == 1 &&
  (m / ap.pc) % 2 == 1 &&
  (m / ap.pd) % 2 == 1

@[expose] public def is4APFree (aps : List AP4) (m : Nat) : Bool :=
  aps.all (fun ap => !containsAP4 m ap)

/-- All submasks of a 4-element list `[a, b, c, d]` of exact size `k ∈ {0,1,2,3}`. -/
@[expose] public def submasksOf4 (vs : List Nat) (k : Nat) : List Nat :=
  match vs with
  | [a, b, c, d] =>
      let ma := pow2 a; let mb := pow2 b; let mc := pow2 c; let md := pow2 d
      match k with
      | 0 => [0]
      | 1 => [ma, mb, mc, md]
      | 2 => [ma + mb, ma + mc, ma + md, mb + mc, mb + md, mc + md]
      | 3 => [ma + mb + mc, ma + mb + md, ma + mc + md, mb + mc + md]
      | _ => []
  | _ => []

@[expose] public def cosetsOfOrder4Go (g : Group16) (d : Nat) :
    Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, a :: rest, acc =>
      let b := mulG g a d
      let c := mulG g b d
      let e := mulG g c d
      let coset := [a, b, c, e]
      cosetsOfOrder4Go g d fuel (rest.filter (fun x => x != a && x != b && x != c && x != e)) (coset :: acc)

/-- Partition `0..15` into the 4 disjoint left cosets of `<d>` (for an order-4 element `d`). -/
@[expose] public def cosetsOfOrder4 (g : Group16) (d : Nat) : List (List Nat) :=
  cosetsOfOrder4Go g d 16 (List.range 16) []

@[expose] public def listMask (vs : List Nat) : Nat :=
  vs.foldl (fun acc v => setBit acc v) 0

@[expose] public def isValidCoset4Partition (apMasks : List Nat) (cs : List (List Nat)) : Bool :=
  cs.length == 4 &&
  cs.all (fun c => c.length == 4) &&
  (cs.foldl (fun acc c => acc + listMask c) 0 == 65535) &&
  (cs.foldl (fun acc c => c.foldl setBit acc) 0 == 65535) &&
  cs.all (fun c =>
    let cm := listMask c
    popcount16 cm == 4 && apMasks.any (· == cm))

/-- Check if all 4 vertices of `am` lie inside subset mask `dom`. -/
@[expose] public def subsetMask (am dom : Nat) : Bool :=
  (maskToList16 am).all (hasBit dom)

/-- Exact exhaustive enumerator of ALL 4-AP-free subsets of size `target` via a verified 4-coset
partition (disjoint sums `s0 + s1 + s2 + s3` with zero bitwise ops!). -/
@[expose] public def enumByCoset4 (apMasks : List Nat) (cs : List (List Nat)) (target : Nat) : List Nat :=
  match cs with
  | [c0, c1, c2, c3] =>
      let m0 := listMask c0
      let m01 := m0 + listMask c1
      let m012 := m01 + listMask c2
      let aps1 := (apMasks.filter (fun am => subsetMask am m01)).map maskToAP4
      let aps2 := (apMasks.filter (fun am => subsetMask am m012 && !subsetMask am m01)).map maskToAP4
      let aps3 := (apMasks.filter (fun am => !subsetMask am m012)).map maskToAP4
      let ks := [0, 1, 2, 3]
      ks.foldl (fun acc k0 =>
        if k0 > target || k0 + 9 < target then acc else
        (submasksOf4 c0 k0).foldl (fun acc0 s0 =>
          ks.foldl (fun acc1 k1 =>
            if k0 + k1 > target || k0 + k1 + 6 < target then acc1 else
            (submasksOf4 c1 k1).foldl (fun acc1' s1 =>
              let s01 := s0 + s1
              if !is4APFree aps1 s01 then acc1' else
              ks.foldl (fun acc2 k2 =>
                if k0 + k1 + k2 > target || k0 + k1 + k2 + 3 < target then acc2 else
                let k3 := target - (k0 + k1 + k2)
                (submasksOf4 c2 k2).foldl (fun acc2' s2 =>
                  let s012 := s01 + s2
                  if !is4APFree aps2 s012 then acc2' else
                  (submasksOf4 c3 k3).foldl (fun acc3 s3 =>
                    let s := s012 + s3
                    if is4APFree aps3 s then s :: acc3 else acc3) acc2') acc2) acc1') acc1) acc0) acc) []
  | _ => []

@[expose] public def enumHalf8Go (apsHalf : List AP4) :
    List Nat → Nat → Nat → List Nat → List Nat
  | _, 0, cur, acc => if is4APFree apsHalf cur then cur :: acc else acc
  | [], _ + 1, _, acc => acc
  | v :: rest, need + 1, cur, acc =>
      if rest.length < need then acc
      else
        let acc1 := enumHalf8Go apsHalf rest need (cur + pow2 v) acc
        enumHalf8Go apsHalf rest (need + 1) cur acc1

/-- Exact exhaustive enumerator of ALL 4-AP-free subsets of an 8-element half `vs` of exact size `k`. -/
@[expose] public def enumHalf8BySize (apsHalf : List AP4) (vs : List Nat) (k : Nat) : List Nat :=
  enumHalf8Go apsHalf vs k 0 []

/-- Exact exhaustive enumerator of ALL 4-AP-free subsets of size `target` via an 8+8 half split
`(h0, h1)` (`h0 ⊔ h1 = 0..15`), pruning each half against its internal 4-APs first. -/
@[expose] public def enumByHalf8 (apMasks : List Nat) (h0 h1 : List Nat) (target : Nat) : List Nat :=
  let m0 := listMask h0
  let m1 := listMask h1
  let aps0 := (apMasks.filter (fun am => subsetMask am m0)).map maskToAP4
  let aps1 := (apMasks.filter (fun am => subsetMask am m1)).map maskToAP4
  let apsCross := (apMasks.filter (fun am => !subsetMask am m0 && !subsetMask am m1)).map maskToAP4
  (List.range 9).foldl (fun acc k0 =>
    if k0 > target || target - k0 > 8 then acc else
    let k1 := target - k0
    let s0s := enumHalf8BySize aps0 h0 k0
    if s0s.isEmpty then acc else
    let s1s := enumHalf8BySize aps1 h1 k1
    if s1s.isEmpty then acc else
    s0s.foldl (fun acc0 s0 =>
      s1s.foldl (fun acc1 s1 =>
        let s := s0 + s1
        if is4APFree apsCross s then s :: acc1 else acc1) acc0) acc) []

/-! ## Grouped Exact Bipartite Gram Moments (`Tr(ρ^2)`, `Tr(ρ^3)`, Rectangularity, Block Count) -/

/-- Project 16-bit mask `m` onto the vertices in `verts` (pure kernel-primitive `+`, `/`, `%`). -/
@[expose] public def projectMask (verts : List Nat) (m : Nat) : Nat :=
  verts.foldl (fun acc v => if hasBit m v then acc + pow2 v else acc) 0

@[expose] public def addRight (l r : Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => [(l, [r])]
  | (k, rs) :: rest =>
      if l < k then (l, [r]) :: (k, rs) :: rest
      else if l == k then (k, insertSorted r rs) :: rest
      else (k, rs) :: addRight l r rest

@[expose] public def addBucket (rs : List Nat) : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => [(rs, 1)]
  | (k, cnt) :: rest =>
      if rs == k then (k, cnt + 1) :: rest
      else (k, cnt) :: addBucket rs rest

@[expose] public def sortedInterLenGo : Nat → List Nat → List Nat → Nat
  | 0, _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | fuel + 1, x :: xs, y :: ys =>
      if x == y then 1 + sortedInterLenGo fuel xs ys
      else if x < y then sortedInterLenGo fuel xs (y :: ys)
      else sortedInterLenGo fuel (x :: xs) ys

@[expose] public def sortedInterLen (xs ys : List Nat) : Nat :=
  sortedInterLenGo (xs.length + ys.length) xs ys

@[expose] public def checkBucketsDisj : List (List Nat × Nat) → Bool
  | [] => true
  | (rs, _) :: rest =>
      rest.all (fun (rs2, _) => sortedInterLen rs rs2 == 0) && checkBucketsDisj rest

/-- Fast 16-bucket split of `addRight` by `l % 16` (16× faster kernel reduction for `SD16`/`Q16`/`Pauli`). -/
@[expose] public def addRight16 (l r : Nat) :
    Nat → List (List (Nat × List Nat)) → List (List (Nat × List Nat))
  | _, [] => []
  | 0, b :: bs => addRight l r b :: bs
  | k + 1, b :: bs => b :: addRight16 l r k bs

@[expose] public def init16Buckets : List (List (Nat × List Nat)) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

/-- Exact cut analysis summary: `(tr2Num, tr2Den, tr3Num, tr3Den, isRect, numBuckets)`. -/
@[expose] public def analyzeCutExact (opts : List Nat) (hm : Nat) :
    Nat × Nat × Nat × Nat × Bool × Nat :=
  let leftVerts := maskToList16 hm
  let l2r16 := opts.foldl (fun acc m =>
    let l := projectMask leftVerts m
    let r := m - l
    addRight16 l r (l % 16) acc) init16Buckets
  let buckets := l2r16.foldl (fun acc grp =>
    grp.foldl (fun acc2 (_, rs) => addBucket rs acc2) acc) []
  let B := buckets.length
  let W := opts.length
  let isRect := checkBucketsDisj buckets
  if isRect then
    let p2 := buckets.foldl (fun acc (rs, c) => let w := c * rs.length; acc + w * w) 0
    let p3 := buckets.foldl (fun acc (rs, c) => let w := c * rs.length; acc + w * w * w) 0
    let d2 := W * W
    let d3 := W * W * W
    let g2 := Nat.gcd p2 d2
    let g3 := Nat.gcd p3 d3
    (p2 / g2, d2 / g2, p3 / g3, d3 / g3, true, B)
  else
    let p2 := buckets.foldl (fun acc (rsi, ci) =>
      buckets.foldl (fun acc2 (rsj, cj) =>
        let g := sortedInterLen rsi rsj
        acc2 + ci * cj * g * g) acc) 0
    let p3 := buckets.foldl (fun acc (rsi, ci) =>
      buckets.foldl (fun acc2 (rsj, cj) =>
        let gij := sortedInterLen rsi rsj
        if gij == 0 then acc2 else
        buckets.foldl (fun acc3 (rsk, ck) =>
          let gjk := sortedInterLen rsj rsk
          if gjk == 0 then acc3 else
          let gki := sortedInterLen rsk rsi
          acc3 + ci * cj * ck * gij * gjk * gki) acc2) acc) 0
    let d2 := W * W
    let d3 := W * W * W
    let g2 := Nat.gcd p2 d2
    let g3 := Nat.gcd p3 d3
    (p2 / g2, d2 / g2, p3 / g3, d3 / g3, false, B)

/-! ## Kernel-Verified Group Axioms, 68 Index-2 Subgroups, and Iso-Triple Coincidence -/

public theorem valid_C16 : isValidGroup16 .C16 = true := rfl
public theorem valid_C4xC4 : isValidGroup16 .C4xC4 = true := rfl
public theorem valid_C8xC2 : isValidGroup16 .C8xC2 = true := rfl
public theorem valid_C4xC2xC2 : isValidGroup16 .C4xC2xC2 = true := rfl
public theorem valid_C2_4 : isValidGroup16 .C2_4 = true := rfl
public theorem valid_D16 : isValidGroup16 .D16 = true := rfl
public theorem valid_SD16 : isValidGroup16 .SD16 = true := rfl
public theorem valid_M16 : isValidGroup16 .M16 = true := rfl
public theorem valid_Q16 : isValidGroup16 .Q16 = true := rfl
public theorem valid_C4_C4 : isValidGroup16 .C4_C4 = true := rfl
public theorem valid_D8xC2 : isValidGroup16 .D8xC2 = true := rfl
public theorem valid_Q8xC2 : isValidGroup16 .Q8xC2 = true := rfl
public theorem valid_Pauli : isValidGroup16 .Pauli = true := rfl
public theorem valid_SG16_3 : isValidGroup16 .SG16_3 = true := rfl

public theorem all14_group_axioms :
    isValidGroup16 .C16 = true ∧ isValidGroup16 .C4xC4 = true ∧
    isValidGroup16 .C8xC2 = true ∧ isValidGroup16 .C4xC2xC2 = true ∧
    isValidGroup16 .C2_4 = true ∧ isValidGroup16 .D16 = true ∧
    isValidGroup16 .SD16 = true ∧ isValidGroup16 .M16 = true ∧
    isValidGroup16 .Q16 = true ∧ isValidGroup16 .C4_C4 = true ∧
    isValidGroup16 .D8xC2 = true ∧ isValidGroup16 .Q8xC2 = true ∧
    isValidGroup16 .Pauli = true ∧ isValidGroup16 .SG16_3 = true :=
  ⟨valid_C16, valid_C4xC4, valid_C8xC2, valid_C4xC2xC2, valid_C2_4,
   valid_D16, valid_SD16, valid_M16, valid_Q16, valid_C4_C4,
   valid_D8xC2, valid_Q8xC2, valid_Pauli, valid_SG16_3⟩

public theorem each_group_index2_counts :
    (checkIndex2Exact .C16 = true ∧ (allIndex2Subgroups .C16).length = 1) ∧
    (checkIndex2Exact .C4xC4 = true ∧ (allIndex2Subgroups .C4xC4).length = 3) ∧
    (checkIndex2Exact .C8xC2 = true ∧ (allIndex2Subgroups .C8xC2).length = 3) ∧
    (checkIndex2Exact .C4xC2xC2 = true ∧ (allIndex2Subgroups .C4xC2xC2).length = 7) ∧
    (checkIndex2Exact .C2_4 = true ∧ (allIndex2Subgroups .C2_4).length = 15) ∧
    (checkIndex2Exact .D16 = true ∧ (allIndex2Subgroups .D16).length = 3) ∧
    (checkIndex2Exact .SD16 = true ∧ (allIndex2Subgroups .SD16).length = 3) ∧
    (checkIndex2Exact .M16 = true ∧ (allIndex2Subgroups .M16).length = 3) ∧
    (checkIndex2Exact .Q16 = true ∧ (allIndex2Subgroups .Q16).length = 3) ∧
    (checkIndex2Exact .C4_C4 = true ∧ (allIndex2Subgroups .C4_C4).length = 3) ∧
    (checkIndex2Exact .D8xC2 = true ∧ (allIndex2Subgroups .D8xC2).length = 7) ∧
    (checkIndex2Exact .Q8xC2 = true ∧ (allIndex2Subgroups .Q8xC2).length = 7) ∧
    (checkIndex2Exact .Pauli = true ∧ (allIndex2Subgroups .Pauli).length = 7) ∧
    (checkIndex2Exact .SG16_3 = true ∧ (allIndex2Subgroups .SG16_3).length = 3) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

public theorem abelian_partition_exact :
    allGroups16.countP isAbelian16 = 5 ∧
    allGroups16.countP (fun g => !isAbelian16 g) = 9 ∧
    (1 + 3 + 3 + 7 + 15 = 29) ∧
    (3 + 3 + 3 + 3 + 3 + 7 + 7 + 7 + 3 = 39) ∧
    (29 + 39 = 68) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

public theorem iso_triple_identical_spectrum_and_4aps :
    orderSpectrum16 .C4xC4 = (1, 3, 12, 0, 0) ∧
    orderSpectrum16 .Q8xC2 = (1, 3, 12, 0, 0) ∧
    orderSpectrum16 .C4_C4 = (1, 3, 12, 0, 0) ∧
    (extract4APMasks .C4xC4).length = 24 ∧
    (extract4APMasks .Q8xC2).length = 24 ∧
    (extract4APMasks .C4_C4).length = 24 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end RenyiEntanglement.Order16
