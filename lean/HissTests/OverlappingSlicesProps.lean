-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lemon4ksan

-- Handwritten `#guard` checks over `HissTests.Gen.OverlappingSlices`: what
-- `goose run` prints for tests/fixtures/overlapping_slices.goose.
import HissTests.Gen.OverlappingSlices

namespace HissTests.OverlappingSlicesProps

open HissTests.Gen.OverlappingSlices

-- Arguments apart: two arrays, the caller's own parameters, a holder of
-- `const` slices beside their array, a slice a callee returns beside the
-- buffer it writes (goose run: `apart 97345 102345 25 4567`).
#guard other_array == .ok 97345 && caller_params == .ok 102345
#guard const_holder == .ok 25 && slice_result == .ok 4567

end HissTests.OverlappingSlicesProps
