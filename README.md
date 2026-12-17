# A Lower Bound for Small Fourier Components in Orthogonal Computation

[arXiv:2612.26900](https://arxiv.org/abs/2612.26900) · [Paper (PDF)](fourier_lowerbound_openai.pdf) · [LaTeX source](main.tex) · [Lean 4 theorem](lean/FourierLowerBound/Main.lean) · [Verification log](lean/build.log)

**Can a Fourier transform become cheaper to compute if we hide it in the low-order bits of the output?** Nir Ailon [posed this question in 2019](https://arxiv.org/abs/1907.07471). This paper gives a stronger lower bound for the Walsh–Hadamard transform, the Fourier transform on binary strings.

## The problem

Let $F$ be the normalized Walsh–Hadamard matrix of order $n/2$. Write $s=\sin\alpha$ and $c=\cos\alpha$. Consider the orthogonal matrix

$$
X_\alpha =
\begin{pmatrix}
cI & sF \\
-sF^{\mathsf T} & cI
\end{pmatrix}.
$$

As $\alpha$ approaches zero, $X_\alpha$ approaches the identity. Yet the entire Fourier transform is still there. Give the circuit two copies of a vector $x$. Since $F$ is symmetric, the outputs are $cx+sFx$ and $cx-sFx$. Subtract them and divide by $2s$ to recover $Fx$ in linear time.

The circuit must compute $X_\alpha$ exactly on **every** real input. All $n$ coordinates hold input data, and each gate rotates any two coordinates in place by an arbitrary angle. Every intermediate transformation has condition number one.

## Main result

For every power of two $n\ge 2$ and every $0<\alpha\le\pi/4$, any such circuit with $m$ gates satisfies

$$
\boxed{m \ge \frac{n}{12}\sqrt{\sin\alpha}\,\log_2 n.}
$$

The angle may depend on $n$. The earlier matrix-entropy argument gave a lower bound proportional to $s\,n\log n$. The new bound replaces $s$ by $\sqrt{s}$, so the improvement over that argument grows as $s$ decreases.

For example, take $s=1/\sqrt{\log_2 n}$. Both the entropy argument and the bound obtained from [OpenAI's work on unrestricted linear circuits](https://github.com/openai/math/blob/main/lean/docs/379.md#finite-fourier-transforms) give $\Omega(n\sqrt{\log n})$ in this case. The new theorem gives $\Omega(n(\log n)^{3/4})$.

**Open question.** How much can the cost actually fall as $s$ tends to zero? Ailon conjectured a cost of order $n\log n/\log(1/s)$ for small $s$ in the range where this exceeds the unrestricted lower bound.

## Verify the theorem in Lean 4

The formalization proves the full inequality above, including the constant $1/12$. Start with the [circuit and target definitions](lean/FourierLowerBound/Model.lean) and the theorem `FourierLowerBound.V2.physical_one_twelfth` in [Main.lean](lean/FourierLowerBound/Main.lean).

With Git, Bash, and [Elan](https://github.com/leanprover/elan#installation) installed, run the following from the repository root. The first build needs internet access to fetch the pinned dependencies.

```bash
cd lean
lake exe cache get
bash check.sh --replay
```

The project pins Lean 4.36.0 and a specific Mathlib revision. The script builds the project, prints the theorem and its axioms, and asks Lean's kernel to replay the project declarations in a fresh environment containing only the external imports. The [recorded run](lean/build.log) checked 741 declarations across 51 modules. The main theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

### How the formal proof differs from the paper

The paper bounds how often moving eigenvalues cross $-1$. The Lean proof obtains the needed estimate by comparing the circuit at two fixed times. A determinant identity bounds the total angular change contributed by individual phase shifts. This avoids tracking eigenvalues through collisions.

See the [mathematical explanation of the alternative argument](lean/AlternateOuter.txt) and the [guide to the Lean modules](lean/STATUS.txt).

## Contributions

Nir Ailon formulated the problem, directed the research, checked the original proof of the square-root dependence, and wrote the foreword. As described in the foreword, an AI agent using an OpenAI frontier language model discovered the proof and wrote the paper from the abstract onward. OpenAI language models also developed the Lean formalization.

## Citation

```bibtex
@misc{ailonOpenAI2026smallFourier,
  title         = {A Lower Bound for Small {Fourier} Components in Orthogonal Computation},
  author        = {Ailon, Nir and {OpenAI}},
  year          = {2026},
  eprint        = {2612.26900},
  archivePrefix = {arXiv},
  primaryClass  = {cs.CC},
  url           = {https://arxiv.org/abs/2612.26900}
}
```
