# Bounds for Jordan products

The fixed source is [Zhenhua Wang, arXiv 2306.13791v4](https://arxiv.org/pdf/2306.13791v4), SHA-256 `75f6fc54f96ed8e7a455a2074a81a603d437a5ddb9bd400eea958ad57dd0f4bf`. The source PDF, pp. 2–7, fixes left nesting in §2 and the ordered pairs surrounding the previous value in §3. The implementation uses independent proofs. It does not reproduce the PDF or its supplementary materials.

In an associative algebra over the reals the input jets have constant term one. Multiplication keeps the ordered cross term. Averaging the two products cancels the ordering difference through degree two. The folds handle arbitrary finite length in Theorem 2.1 and an arbitrary number of pairs in Theorem 3.1.

The analytic statements use the finite complex matrix algebra in operator norm. Each of the two opposite words has the same total generator mass b. The exact exponential has mass at most b. The general product-formula tail in Qatlib bounds each third-order remainder by exp(x) x³ / 6 with x = |t| b. After averaging and comparison to the exact exponential, the constant becomes 1/3. The power perturbation bound for noncommuting matrices then gives b³ exp(b)/(3n²) with no Hermitian or commutation hypothesis.

This establishes the binary and single-triple cases and their limits, with an explicit four-step consumer. It leaves open the extension of the analytic estimate to arbitrary Banach algebras, general list lengths and the full symmetric specialization. The proof concerns approximation in norm. The Jordan average need not be unitary and there is no hardware resource claim.
