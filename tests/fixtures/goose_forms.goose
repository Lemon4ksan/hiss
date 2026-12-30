// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// RUN: goose build -O2 -o %t.exe %s
// RUN: %t.exe
// CHECK: quote 39 raw 6 9
// CHECK: picks 4 12

// Forms goose takes that hiss read otherwise: `'''`, a """ string whose
// opening line ends in spaces or that holds blank lines (goose_spec.md §2),
// and type arguments with a comma in a list (goose's TryParseTyArgs);
// translated to lean/HissTests/Gen/GooseForms.lean.

fn quote_char() -> u8 { return '''; }

fn raw_spaces() -> const u8[:] {
    return """   
        ab
          c
        """;
}

fn raw_blank() -> const u8[:] {
    return """
        ab

 
			
         x 
        """;
}

fn pick<A, B>(a: A, b: B) -> A { return a; }

fn add(x: i64, y: i64) -> i64 { return x + y; }

fn picked_arg() -> i64 { return add(pick<i64, u8>(1, 2), 3); }

fn picked_elem() -> i64 {
    let xs = [pick<i64, u8>(5, 6), 7];
    return xs[0] + xs[1];
}

fn main() {
    print("quote ", quote_char(), " raw ", raw_spaces().len, " ", raw_blank().len);
    print("picks ", picked_arg(), " ", picked_elem());
}
