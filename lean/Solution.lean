-- SPDX-License-Identifier: Apache-2.0
module

public import RenyiEntanglement

/-! # Palomar Solution: Exact-Integer Rényi-$\alpha$ Entanglement Splitting & Pauli Mirage -/

set_option autoImplicit false

namespace RenyiEntanglement.Challenge

public theorem rectUnion_kth_moment_target (rs : List Rect) (k : Nat) (hk : 1 ≤ k) :
    gramMoment rs k = areaPowerSum rs k :=
  RenyiEntanglement.rectUnion_kth_moment rs k hk

public theorem flat_rect_all_renyi_exact_target (rs : List Rect) (w k : Nat) (hk : 1 ≤ k)
    (hunif : ∀ r ∈ rs, r.area = w) :
    rs.length ^ (k - 1) * gramMoment rs k = (totalMass rs) ^ k :=
  RenyiEntanglement.flat_rect_all_renyi_exact rs w k hk hunif

public theorem pauli_renyi2_mirage_target :
    pauliMirageRects.length = 6 ∧
    totalMass pauliMirageRects = 768 ∧
    4 * gramMoment pauliMirageRects 2 = (totalMass pauliMirageRects) ^ 2 ∧
    144 * gramMoment pauliMirageRects 3 = 11 * (totalMass pauliMirageRects) ^ 3 ∧
    16 * gramMoment pauliMirageRects 3 > (totalMass pauliMirageRects) ^ 3 :=
  RenyiEntanglement.pauli_renyi2_mirage_theorem

public theorem pauli_three_phase_atlas_target :
    let res := Order16.verifyCoset4Group .Pauli 1 10 768
    res.1 = true ∧ res.2.length = 7 ∧
    Order16.countSig res.2 (1, 4, 11, 144, true, 6) = 3 ∧
    Order16.countSig res.2 (5, 18, 1, 12, true, 4) = 3 ∧
    Order16.countSig res.2 (7, 12, 61, 144, false, 4) = 1 :=
  Order16.atlas_Pauli

end RenyiEntanglement.Challenge
