# Results

## Uniform labeled inequalities

`UniformLSI.uniform_labeled_inequalities` is the formal counterpart of the source theorem “Uniform labeled inequalities.” Fix an integer dimension $d\ge 2$, an exponent $0\le s\le d-2$, a scale $a\gt 0$, a real upper bound $B$, and real bounds $0\lt q_-\le 1\le q_+$. There exist real constants $C,C_{\mathrm P}$ depending only on these fixed data. They work for every integer $N\ge 2$, $\beta\in[0,B]$, $\varepsilon\ge 0$, and family of measurable $q_i$ on the unit flat torus satisfying $q_-\le q_i\le q_+$ almost everywhere and $\int q_i\,dm=1$, where $m$ is Haar probability. The family can vary with $N,\beta,\varepsilon$ and may differ across labels. [Exact Lean theorem](../UniformLSI/Frozen/UniformLabeledInequalities.lean).

The conclusion includes that the following Gibbs law is a probability measure:

$$
P(dX)=Z^{-1}\exp\!\left[-\frac{\beta}{N}\sum_{i\lt j}g_\varepsilon(x_i-x_j)\right]
             \prod_{i=1}^N q_i(x_i)\,m^{\otimes N}(dX).
$$

Here $Z$ is the normalizing integral. The heat-regularized kernel is defined by a heat integral. Its Fourier coefficient at $k=0$ is zero, and at $k\ne0$ it is $a(2\pi|k|)^{s-d}\exp(-4\pi^2|k|^2\varepsilon)$. At $\varepsilon=0$ the theorem uses the singular law, with the collision convention described in the [deviation record](ERRATA-AND-DEVIATIONS.md). [Gibbs law](../UniformLSI/Frozen/GibbsLaw.lean), [kernel](../UniformLSI/Frozen/Kernel.lean) and [Fourier characterization](../UniformLSI/Frozen/KernelCharacterization.lean).

For every real $f\in L^2(P)$ and vector field $v\in L^2(P;\mathbb R^{Nd})$ with $(f,v)$ in the closure of the graph of the full labeled gradient of smooth tests, one may enlarge $C$ to $\max(C,0)$ and write the two conclusions as

$$
\mathrm{Ent}_P(f^2)\le C\|v\|_{L^2(P)}^2,\qquad
\mathrm{Var}_P(f)\le C_{\mathrm P}\|v\|_{L^2(P)}^2.
$$

In Lean the first right-hand side is `ENNReal.ofReal (C * ‖v‖ ^ 2)`. The closed-graph gradient is unique by `gradientForm_closable_and_core`, and the energy on smooth tests is $\int\sum_i|\nabla_i f|^2\,dP$. The entropy is $P(F\log F)-P(F)\log P(F)$ for $F=f^2$ in the finite branch, using $0\log0=0$, with value $+\infty$ if $F\log F$ is not integrable. [Closed graph](../UniformLSI/Frozen/GradientGraphClosure.lean), [closability](../UniformLSI/Frozen/GradientFormClosableAndCore.lean) and [extended entropy](../UniformLSI/Frozen/EntropyExt.lean).

## Theorem exports

The name in each row is under `UniformLSI`. Each link gives the exact binders and conclusions.

| Declaration | Content |
| --- | --- |
| [`uniform_labeled_inequalities`](../UniformLSI/Frozen/UniformLabeledInequalities.lean) | Uniform periodic LSI and Poincaré inequalities on the closed labeled gradient graph. |
| [`gradientForm_closable_and_core`](../UniformLSI/Frozen/GradientFormClosableAndCore.lean) | Closability and equality of the closed smooth and collision-free smooth gradient graphs for the specified Gibbs law. |
| [`smooth_mem_smoothGraph`](../UniformLSI/Frozen/SmoothMemSmoothGraph.lean) | Smooth tests and their labeled gradients give elements of the smooth graph for finite measures. |
| [`labeledGradient_coverProj`](../UniformLSI/Frozen/LabeledGradientCoverProj.lean) | Agreement of the labeled gradient with the gradient of the lifted test on the Euclidean cover. |
| [`entropyExt_formula_nonneg`](../UniformLSI/Frozen/EntropyExtFormulaNonneg.lean) | Integrability of the nonnegative argument in the finite branch and nonnegativity of the real entropy formula. |
| [`gibbsLaw_wellDefined`](../UniformLSI/Frozen/GibbsLawWellDefined.lean) | Integrability of the Gibbs weight, positivity of its integral, and the probability law. |
| [`gibbsLaw_collision_value`](../UniformLSI/Frozen/GibbsLawCollisionValue.lean) | Invariance of the normalized law under changing the kernel at zero. |
| [`heatKernel_summable`](../UniformLSI/Frozen/HeatKernelSummable.lean) | Summability of the heat-kernel series at positive time. |
| [`heatKernel_fourierCoeff`](../UniformLSI/Frozen/HeatKernelFourierCoeff.lean) | Fourier coefficients of the heat kernel at positive time. |
| [`kernel_integrand_integrable`](../UniformLSI/Frozen/KernelIntegrandIntegrable.lean) | Integrability of the time integrand when $\varepsilon\ne 0$ or $x\ne 0$. |
| [`kernel_characterization`](../UniformLSI/Frozen/KernelCharacterization.lean) | Kernel integrability, Fourier coefficients, and almost-everywhere uniqueness under Haar probability. |

## Scope

The headline result concerns a single periodic kernel, mean-field coupling, and the full labeled gradient. This package makes no whole-space LSI claim. Finite mixtures, the one-coordinate conditional threshold, general manifold inequalities, and claims outside the displayed parameter range are outside the scope of the theorem exports. The Euclidean cover provides coordinates for the periodic gradient.
