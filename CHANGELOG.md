# Changelog

## [0.7.2](https://github.com/Lemon4ksan/hiss/compare/v0.7.1...v0.7.2) (2026-12-28)


### Bug Fixes

* **emit,sema:** give the fields a `..` literal leaves their type's default ([2f6c4bd](https://github.com/Lemon4ksan/hiss/commit/2f6c4bdf30036ce24a71823a904796a495438b11))
* **emit:** name a struct renamed for a namespace collision alike in every use ([498ae48](https://github.com/Lemon4ksan/hiss/commit/498ae4855531b733030a594c9cac721017fb35c1))
* **hir,emit:** name a positional struct literal's values after its fields ([3d3f998](https://github.com/Lemon4ksan/hiss/commit/3d3f99852d1cc427bf88d64406fe1633fd39419a))
* **hir,sema,emit:** write the defaults of the parameters a call leaves out ([5c72fcb](https://github.com/Lemon4ksan/hiss/commit/5c72fcb3dd15b96673507d054e9c3029afff90f5))
* **sema,emit:** declare only the field defaults Lean can evaluate in a structure ([b4431d0](https://github.com/Lemon4ksan/hiss/commit/b4431d0e39407c93f221ab3ebbd8d9013d06d437))
* **sema,emit:** skip what needs a variant type, write variant literals as constructors ([c107411](https://github.com/Lemon4ksan/hiss/commit/c1074116f280892618901ec3a03b156b4c2039be))

## [0.7.1](https://github.com/Lemon4ksan/hiss/compare/v0.7.0...v0.7.1) (2026-12-28)


### Bug Fixes

* **emit,sema:** keep a skip reason on one comment line ([31bae4f](https://github.com/Lemon4ksan/hiss/commit/31bae4f2bef433205fef94fd1851d8e9c56eeff6))
* **emit,sema:** type untyped integer constants as Goose does ([81936d9](https://github.com/Lemon4ksan/hiss/commit/81936d99d74f7479fc6a4afd37667b969005f327))
* **emit:** prime fields and variants named as Lean's own declarations ([e4de8f2](https://github.com/Lemon4ksan/hiss/commit/e4de8f295eb74f7c517c498f7da47d320b1f6b8f))
* **emit:** quote every Lean keyword, from Lean's token table ([8160e77](https://github.com/Lemon4ksan/hiss/commit/8160e773d0c4b51db97ad74c6269712e101b6a0a))
* **parser,emit,sema:** compare qualified constants in match patterns ([f8564e2](https://github.com/Lemon4ksan/hiss/commit/f8564e29833f8ae146bf350b254c115b61d012d8))

## [0.7.0](https://github.com/Lemon4ksan/hiss/compare/v0.6.0...v0.7.0) (2026-12-26)


### Features

* **imports,perf:** resolve external sourced imports, add --pkg-map, and fix large-graph memory/latency blowup ([30358c2](https://github.com/Lemon4ksan/hiss/commit/30358c2987faa52afb75a09aab330e819a19d652))


### Bug Fixes

* **emit,sema:** check a bounded buffer's capacity when it grows ([e4e5f04](https://github.com/Lemon4ksan/hiss/commit/e4e5f0449e5c5619ab68427c0662945830d299d5))

## [0.6.0](https://github.com/Lemon4ksan/hiss/compare/v0.5.0...v0.6.0) (2026-12-25)


### Features

* **emit:** emit top-level main wrapper for --io modules ([#9](https://github.com/Lemon4ksan/hiss/issues/9)) ([ba4c728](https://github.com/Lemon4ksan/hiss/commit/ba4c7280420f4837f5211c1b14d14ba0799056f6))


### Bug Fixes

* **emit:** cast a widened result bound from a call with mutable refs ([100ab9d](https://github.com/Lemon4ksan/hiss/commit/100ab9df9383346ae5eeaaab6d74647eef0cdf2d))
* **emit:** write an array constant of more than 256 elements in chunks ([37d135c](https://github.com/Lemon4ksan/hiss/commit/37d135c6e7308f35bb8f8a0e3f7055ae41b3955c))
* **sema,emit:** harden overload resolution, ns collisions, chunk names, and mut-ref self-assign ([#12](https://github.com/Lemon4ksan/hiss/issues/12)) ([4b337fd](https://github.com/Lemon4ksan/hiss/commit/4b337fd8b4b937ced4aa9744b8259a4308c4e27d))
* **sema,emit:** name same-arity overloads by their parameter types ([fadcd5b](https://github.com/Lemon4ksan/hiss/commit/fadcd5bfee4a33e5bc0244018e43094c1ad349e2))
* **sema:** skip a function that uses a name nothing resolves ([18b660c](https://github.com/Lemon4ksan/hiss/commit/18b660ce9a9fbfeccca1977bd57bc5788ce20d64))

## [0.5.0](https://github.com/Lemon4ksan/hiss/compare/v0.4.1...v0.5.0) (2026-12-25)


### Features

* add hex.goose/generic/string support, soundness fixes, and expanded proofs ([#6](https://github.com/Lemon4ksan/hiss/issues/6)) ([2255ab8](https://github.com/Lemon4ksan/hiss/commit/2255ab89f937196173e8f53467b4382743ce7014))


### Bug Fixes

* **parser,hir,lean:** resolve generic calls, sound repeats, ns aliases, ct_barrier, and Bool cmps ([#4](https://github.com/Lemon4ksan/hiss/issues/4)) ([a794342](https://github.com/Lemon4ksan/hiss/commit/a794342acac27a51f0278b60929434d650b99a81))
* **test:** read version.txt in smoke_test and normalize version header in lean_gen ([#7](https://github.com/Lemon4ksan/hiss/issues/7)) ([99f5a68](https://github.com/Lemon4ksan/hiss/commit/99f5a68ea59af4a427578dc45a681fac838a33f7))
