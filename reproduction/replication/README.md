# Reproducing the calculations

Run all commands from the directory containing the top-level Makefile. The article defines the systems and sections, including the coordinates in which the radius is measured. All scripts use local inputs. For the provenance of the stored records see [Verification](../records/VERIFICATION.md). For an optional isolated full run use `make replay`. To select specific tasks in a working copy, use the following targets.

| Command | Outputs | Meaning |
|---|---|---|
| `make integer` | `data/bounds*.json` and `data/clock*.json` in this directory | Finite rational enclosures for Appendix K on two grids |
| `make numeric` | Seven CSV files in `data/` | Floating-point comparisons with the asymptotic laws |
| `make diagrams` | Two PDFs in `paper/figures/` | Figures 1–2, schematics drawn with [TikZ](../diagrams/) |
| `make figures` | All five PDFs in `paper/figures/` | The two schematics and Figures 3–5 with analytical curves and numerical comparisons |
| `make paper check` | Article, build log, console checks | Rebuild and check data and document consistency without solving an ODE |
| `make evidence` | Transcript and file comparisons | Verify the identity and coverage of stored evidence |
| `make recurrences` | Exact console tests | Compare short steps with dense products and the nonlinear recurrence with a direct cubic sum |
| `make initial-decay` | Four independent rational matrix checks | Test (K.1) against the coefficients used for the chain and check positivity |
| `make refine-contact` | Ratios, actions, scaled variation and time | Recheck the five ordinates and perform one finer floating-point comparison at \(w=1/1600\) |

Each script that writes numerical data accepts `--out DIRECTORY`. Run `contacts.py` before `prefactors.py` in the same output directory. The latter reads `contact_vector.csv`. For Figures 3–5 the plotting script reads `replication/data/`. For a grayscale preview of these three figures run `python3 replication/figures.py --gray --out build/gray`. All PDF figures in the article are vector files.

## Finite checks

These programs use Python integers and `fractions.Fraction`. Decimal inputs are parsed from strings. Keep all digits, especially in the frequency test. Successful execution means the specified comparisons were made with strict margins. The mathematical implications also use the differential inequalities, initial contraction tests and uniqueness arguments in Appendix K.

1. **Affine systems.** `bounds.py` scales by \(10^{220}\), uses degree 175 and maximum step \(1/128\). With `--refine` the settings are \(10^{240},191,1/160\). Each step stores an integer polynomial obtained by rounding down in the coefficient recurrence. The residual includes all these rounding defects and the omitted coefficients of the matrix product. A bound on the symmetric part controls propagation in Euclidean norm. A separate uniform radius encloses the whole step. All steps propagate the enclosure. After the analytically contracting part up to \(-1\), the step is halved if the interior test for a first hit fails. The last step tests endpoints and, when stated, the sign throughout. One unit of slow displacement takes \(1/\varepsilon\) units of physical time in these systems.
2. **What is tested.** The seven rows in `first_hits` are four negative-corner chains, two real four-dimensional oscillator systems and an 18-dimensional rotation. In `merger` the normalized evolution is split at the two moving changes of leader. The endpoint signs refer to the normalized third coordinate at \(v=0.64\), with \(\varepsilon=1/128\). Uniqueness in the bracket and nonreturn at the zero use Proposition K.1. In `sensitive` the six samples of the terminal norm use \(\nu=\nu_0+10^{-36}t\). The convexity estimate of Proposition K.3 (§K.4) is what turns six tests into a statement on an interval. There is a separate first-hit enclosure at \(t=1\). Fields ending in `_times_1e15` use outward rounding after multiplication by \(10^{15}\).
3. **Scalar contact.** `bounds.py` also integrates the two Taylor bounds for the exponential in §K.3 using rationals. Degrees 400 and 401 are replaced by 426 and 427 on refinement. The two nearby heights, terminal cut and hit bracket are stored under `contact`.
4. **Rotating nonlinear system.** `clock.py` uses the three rotating coordinates, \(W=z/\varepsilon\) and \(J=T-(1+1/\varepsilon)(x-a)\) from Proposition K.2. The scaling, degree, maximum step and radius for estimating the tail of the residual are \(10^{90},100,1/200,5\), then \(10^{105},110,1/250,6\). The cone and the two bracket tests give enclosures for \(x,T,W\) for one orbit. The terminal component error bound is in the transformed variables.
5. **Checks on the implementations.** `python3 scripts/check_recurrences.py` compares 12 short linear steps with direct rational dense products, including the error radii. It also recomputes a nonlinear polynomial with a direct cubic triple sum. These tests supplement the two full runs of each enclosure procedure. `scripts/check.py` compares both sets of brackets, settings and counts, and verifies the physical time conversion. For the analytic exclusion on \([-2,-1]\) in the four chains, `scripts/initial_decay.py` uses the generator at \(-1\), checks the nonnegative diagonal slopes, reconstructs the signed quadratic form as a sum of squares and independently computes the positive pivots by Schur complementation. This step does not call the propagator. These checks do not formally verify the Python implementation.

## Numerical comparisons

The rest of this directory uses floating point. Residuals, tolerance changes and agreement with predicted limits describe the listed runs only. None is used to deduce the existence or the order of an asymptotic term.

### A merger zero

`merger.py` integrates all three coupled coordinates of (4.9) after division by the exponential of the integrated maximum and by \(\varepsilon\). It uses \(h=\sqrt{\varepsilon}\), \(z=d/h\), \(q=z^2-\log(1/\varepsilon)/2\), and scaled position \((x+1)/h\). Differentiation at fixed position gives a six-dimensional variational equation. The two moving-boundary terms cancel by continuity of the coefficients. The solver uses Radau with relative and absolute tolerances \(3\,10^{-11},2\,10^{-12}\), followed by a BDF check at \(2\,10^{-11},10^{-13}\). Newton iteration starts at the predicted first correction evaluated at the limiting value \(q_0=-\log(2\sqrt\pi)\).

`merging_zeros.csv` contains five roots, slopes, residuals and the comparison
\((q-q_0)/[-h/(2z)]\) for \(\varepsilon=10^{-4},10^{-6},\ldots,10^{-12}\). In this denominator \(z=d_{\rm num}/h=\sqrt{q_{\rm num}+\log(1/\varepsilon)/2}\) is evaluated at the computed zero, whereas the starting guess uses \(q_0\). The ratios range from 1.715 down to 1.210. The visible discrepancy at finite parameters is significant. Figure 3 pairs the data with the area between the direct and the two-jump paths.

### Negative closure of a chain

`signed.py` uses ordered slopes from 0 to 2, equally spaced for \(k=3,4,5,6\), and also \((0,0.31,1.09,1.57,2)\). The superdiagonal entries are one and the lower left entry is \(-1\). The computation compares the matrix element from the first to the last coordinate between cuts at \(-4,4\) with the homogeneous limit of §7. The real growth and transport factors require tail corrections at these finite cuts.

For clarity, on the right tail write \(w=1/t\), \(g_j=d_k-d_j\) for \(j<k\), and \(l=t d_k-u w^{k-1}\) for the leading root. Solve
\[
 u\prod_{j<k}(g_j-u w^k)=1
\]
on the small branch. The missing real action is the integral of \(-u w^{k-3}\) from 0 to \(1/4\). Normalize the right eigenvector by its last component and the left one by unit pairing. The products of corresponding coordinates are proportional to \(1/(l-t d_j)\). Thus their normalized vector \(\beta\) is obtained by dividing
\[
 \left(\left(-\frac{u w^k}{g_j-u w^k}\right)_{j<k},1\right)
\]
by its sum, and \(l'(t)=\sum_j \beta_j d_j\). The right vector satisfies \(r_j/r_{j+1}=1/(l-t d_j)\). Summing its logarithmic derivatives against \(-\beta_j\) and changing variables gives the missing logarithm of the transport as the integral on the same interval of
\[
 \frac1w\sum_{j<k}\left(\sum_{i\le j}\beta_i\right)
             \frac{l'(t)-d_j}{g_j-u w^k}.
\]
Transposition and reversal of the coordinates give the left formula with slopes \((-d_k,\ldots,-d_1)\). Both real tails are subtracted from the whole-line action and transport. The imaginary action is supported between the turns. Direct quadrature of the leading eigenvalue on the finite interval, split at the two turns, checks the action independently.

`signed_actions.csv` reports these five comparisons. `signed_oscillations.csv` has 197 rows. Each run integrates the normalized real direction and logarithmic norm of the **coupled** system with DOP853. It divides the final matrix element by the growth exponential and twice the finite transport constant. The prediction is \(\cos(\Theta/\eta+\pi(1-1/k))\), with \(\Theta\) the imaginary action. The tolerance pairs are \((2\,10^{-12},8\,10^{-14})\) and \((6\,10^{-10},3\,10^{-12})\). The largest absolute error divided by \(\eta\) is 0.489463 and the largest change with tolerance is below \(6.24\,10^{-10}\). Figure 4 uses the 49 samples for \(k=4\) with \(1/\eta=8,8.25,\ldots,20\), alongside the changing spectrum. Among these 49 points the maximum change with tolerance is below \(2.48\,10^{-10}\). The two real tail quadratures use absolute and relative tolerances \(2\,10^{-12}\).

### A late nonlinear hit

In the two-dimensional example of §9 the target is \(x=t=0.06\), the radius is \(1/4\), the entry cut is \(-0.15\) and the clock is \(1+u\). Here \(z\) denotes a second **fast** variable. `contacts.py` imposes the final radius by boundary value collocation. The `d` column of `contact_vector.csv` records the resulting estimate of \(d_t\). Forward integration from \(u(x_-)=\delta d_t\exp(-x_-^2/\varepsilon)\), \(z(x_-)=0\) can amplify small errors in that estimate. Reusing the stored decimal need not reproduce the collocation accuracy at the target. The comparison uses floating point throughout. The equilibrium \(m_*=u_*\) at the target exceeds the proof's sufficient bound \(\delta/8\).

Set \(w=\sqrt{\varepsilon}\), \(s=x/w\), \(u=w f\), \(z=w^2 g\), and use the variables of Appendix J.4,
\[
 \mathsf L=\log f,\qquad \mathsf Q=\log(\partial_{\log d} \mathsf L),\qquad
 R=\exp(-\mathsf Q)\partial_{\log d}g.
\]
At the initial cut \(g=\mathsf Q=R=0\). The fourth boundary condition is the final circle. A scalar terminal solution expressed with the scaled complementary error function supplies the initial guess. The derivative of the norm at the endpoint divided by its derivative in \(\log d\) gives \(-\partial_t\log d_t\).

The first two rows apply to all eight stored values of `den` \(=1/w\). The last row applies only to \(w=1/1600\). The argument `mesh` sets the sizes of the uniform and geometric parts of the initial grid. The final node counts below refer to \(w=1/1600\). The arguments of `coefficients` are the starting displacement and relative tolerance of DOP853 on the outgoing orbit. Its absolute tolerance is \(10^{-3}\) times the relative tolerance.

| Data | `vector(den,tol,mesh)` | Final nodes recorded | `coefficients(r0,tol)` |
|---|---|---|---|
| Stored values | `vector(den,2e-8,180)` | 6516 | `coefficients(1e-9,1e-12)` |
| Repetition used for `_diff` | `vector(den,3e-7,128)` | No count stored | `coefficients(1e-6,2e-10)` |
| Finer comparison in J.4 | `vector(1600,1e-8,240)` | 7613 | `coefficients(1e-10,2e-13)` |

The clock along the computed orbit uses a three-point Gauss rule per collocation cell. The four adaptive integrals use SciPy 1.18.0 `quad` on \([0,t]\).

| Quantity | File and integrand | Absolute tolerance | Relative tolerance |
|---|---|---|---|
| \(I(t)\) | `contacts.py`, `rate` | `1e-14` | `1.49e-8` (default) |
| Unscaled baseline \(\int_0^t u_*\,dx\) | `contacts.py`, `star` | `1e-14` | `1.49e-8` (default) |
| Branch part of \(L\) | `prefactors.py`, `along_branch(x,b)[0]` | `1e-13` | `1e-13` |
| Branch part of \(L_g\) | `prefactors.py`, `along_branch(x,b)[1]` | `1e-13` | `1e-13` |

These are requested tolerances. Tests at mesh and sample points do not certify a whole continuous trajectory.

* `contact_vector.csv` contains eight runs with \(1/w\) between 40 and 1600. `derivative_action` is \(-\varepsilon\log(-\partial_t\log d_t)\), `branch_action` is \(I(t)\), and `linear_action` is \(t^2\). The columns `clock_excess` and `clock_limit` in this file are the **slow** integrals \(\int u\,dx\) and \(\int u_*\,dx\), respectively. Suffix `_diff` denotes the absolute change on repetition. `profile_diff` is filled only for the two plotted profiles.
* `contact_profiles.csv` samples the profiles for \(1/w=40,160\) at 792 locations each, including a fine mesh near the hit. Figure 5 compares them with the equilibrium and shows the leading Gaussian mass for three choices of height.
* `prefactors.py` evaluates the coefficient and time correction separately. For the graph \(z=Z(x,u)\) use \(\varepsilon Z_x+Z_u F=-Z+u^2\), \(F=u(-2x+u+0.8Z)\). On the branch \(m+0.8m^2=2x\), the frozen graph has \(Z_0=m^2\) and \(Z_{0,u}=2m/(1+\Lambda_*)\). Differentiation of the graph equation gives its next derivatives and the first coefficient in \(\varepsilon\). The two leading integrands are \(0.8(uZ_{0,u}-Z_0)\) and \(-0.8Z_0\). On the frozen outgoing orbit the code evolves \(r=u-m\), the secant \((z-m^2)/r\), the tangent and both primitives until the circle. With \(v=Z_{0,u}\), \(q=Z_{0,uu}\) at the equilibrium, the initial secant and tangent are \(v+q r_0/2\) and \(v+q r_0\). The starting values of the two primitives are \(0.8r_0(mq,-v)/\Lambda_*(t)\). `contact_frozen.csv` records the separate integrals, \(B\) and the sum \(L_g\) for the clock.
* `contact_prefactor.csv` compares the frozen \(B\) against \(wJ(t/w)\exp((I(t)-\text{derivative action})/\varepsilon)\). Here `clock_excess` is in **physical time**, the difference of the two slow integrals divided by \(\varepsilon\). At \(1/w=1600\) the respective estimates of \(B\) are 0.540895 and 0.541409. In (J.7) use the collocation estimate of \(d_t\) from that row of `contact_vector.csv`. This gives \(\log(m_\delta(t)/(0.25d_t))+L_g(t)=6.26955\) to the quoted precision, compared with 6.27116 from the computed orbit. Substituting only the leading term of (9.12) changes the finite value to 6.26892. These are tests at a prescribed radius and do not establish an admissible uniform radius in the theorem.

Appendix J.4 derives the equations for measuring the variation and the clock in the example (9.24). With \(A=-\varepsilon\log(-\partial_t\log d_t)\), the comparison uses \(wJ(t/w)\exp((I-A)/\varepsilon)\). At the final parameter \(I/\varepsilon=9645.67\), so evaluating the exponentially small quantity directly in binary64 would lose it. `observables.py` checks the stored ratios and converts clock integrals to physical units without integration. With `--refine` it also runs `vector(1600, 1e-8, 240)` and `coefficients(1e-10, 2e-13)`. The last two lines of the [record](../records/evidence/observations.log) pair the 6516- and 7613-node results with their respective outgoing computations. The absolute changes reported in J.4 compare these printed values at 13 significant digits. The earlier line labelled “Two-mesh differences” uses the `_diff` columns and fixed branch data.
