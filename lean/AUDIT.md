# Verification record

The source is a single Lean 4 module. A clean directory contained only `Cube.lean` before the build. The search path contained the compiled libraries of the locked mathlib package and its dependencies. No previous build product of this project was on the search path.

- Lean 4.19.0, release commit `6caaee842e94`
- Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`
- Compiler invocation with dependencies available on `LEAN_PATH` was `lean -j1 -o Cube.olean Cube.lean`
- Exit code 0, no warnings
- SHA-256 of `Cube.lean` as distributed with LF line endings is `ec0ff326eb2773bbcb26ce9883db9dbe3fae9f99f94b6dd0ded0db4ee949071c`

## Kernel dependencies

The five `#print axioms` commands at the end of the source reported the following.

```text
'Cube.partialV' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cube.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cube.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cube.morse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cube.inverseSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope

The definition of `Stationary` uses three partial derivatives of the original eight-term potential and excludes the vertices. The classification is quantified over every real exponent greater than one and every real coordinate triple. The count is the cardinality of that set. The stability certificates are the directional derivatives of the normalized gradient on three orthogonal directions at each orbit representative. They determine the signs of the Hessian eigenvalues because the normalizing scalar is positive.

The paper also explains a comparison with a line-restriction theorem and the dynamical interpretation of the Hessian signs. The Lean proof is independent of that comparison and does not formalize a general theorem on dynamical systems.
