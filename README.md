# Critical points of the Riesz potential of a cube

For eight equal sources at the vertices of $\{-1,1\}^3$, the potential

$$
V_p(X)=\sum_{v\in\{-1,1\}^3}\|X-v\|^{-p}
$$

has exactly **19 critical points** away from the sources for every real $p>1$. They are all nondegenerate.

| Representative | Orbit under signed permutations | Morse index |
| --- | ---: | ---: |
| $(0,0,0)$ | 1 | 0 |
| $(u,0,0)$ | 6 | 1 |
| $(v,v,0)$ | 12 | 2 |

Here $u$ and $v$ are the unique positive roots in $(0,1)$ of the face and edge equations in Section 4. At $p=2$, $u=\sqrt{2\sqrt{3}-3}$ and $v^2$ is the unique zero in $(0,1)$ of $27+72X-104X^2-32X^3-16X^4$.

[Paper](paper/cube.pdf) · [LaTeX](paper/cube.tex) · [Lean source](lean/Cube.lean) · [Verification record](lean/AUDIT.md)

## Proof

A strict inequality for symmetric secant slopes excludes unequal nonzero coordinate magnitudes. A weighted derivative is positive on each body diagonal. On the two remaining types of rays, two applications of the mean value theorem and a polynomial identity prove that the root is unique and simple. The same secant inequality determines the transverse Hessian signs.

## Check the formalization

Install Lean through Elan. The project pins Lean 4.19.0 and the mathlib revision in the manifest. From the repository root run

```sh
cd lean
lake exe cache get
lake env lean -j1 Cube.lean
```

The last command checks the single source file and prints the axioms of five declarations. A full library build is also available with `lake build Cube`. The main statements are `Cube.classification`, `Cube.count`, `Cube.morse`, and `Cube.inverseSquare`. Section 7 of the paper explains how the definitions encode the potential and the three Hessian eigendirections at each representative.

## Typeset the paper

From the repository root, using a current TeX Live distribution with the New PX fonts, run

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error cube.tex
pdflatex -no-shell-escape -halt-on-error cube.tex
```

The bibliography is included in the LaTeX source.
