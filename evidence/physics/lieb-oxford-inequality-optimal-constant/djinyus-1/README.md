# A two-sided enclosure of the three-dimensional Lieb–Oxford constant

The certificate gives

$$1.444230751526970063601369\ \le C_{\rm LO}\ \le 1.532282731834.$$

The upper endpoint improves the checker-passed PC-591 submission of 1.532813006302011 by 0.000530274468011. The lower endpoint evaluates the familiar unit-density BCC trial energy with directed rounding. Equality of the optimal constant with the BCC value remains open. [PC-591 comparison](https://github.com/OpenRSI-Foundation/physics-commons/issues/247)

Run `python3 -I run.py` with NumPy. The script contains the integer shell data and hexadecimal nodal values. It verifies the whole quadrant, integrates the resulting function, and prints the two exact decimal endpoints. The offline optimizer has no role in verification.

## Upper endpoint

Let $\sigma_r$ be unit mass on the sphere of radius $r$. Write $\mu=\sum_i p_i\sigma_{r_i}$ and $\zeta_l=\sum_i z_{li}\sigma_{r_i}$. The checker verifies $p_i\ge0$, $\sum p_i=1$ and $\sum_i z_{li}=0$ for every channel. Put $W_{ij}=p_ip_j-\sum_l z_{li}z_{lj}$ and $D=\frac12\sum_{ij}p_ip_j/\max(r_i,r_j)$.

The shell reduction follows from the proof of Theorem 1 of Lewin, Lieb and Seiringer. For independent uniform signs use the auxiliary measure $\nu=\mu+\sum_l\epsilon_l\zeta_l$ in their equation (16). The measure smearing the point charges is the positive probability $\mu$. The auxiliary charge enters (16) through positivity of the Coulomb quadratic form on signed charges. It has finite energy: Newton's theorem bounds the absolute-charge energy of the density-weighted mixture of rescaled $|\nu|$ by $\|\nu\|_{\rm TV}^2D(\rho,\rho)$, which is finite by interpolation and Hardy–Littlewood–Sobolev. Averaging the bilinear combination $\Phi_{\mu\nu}+\Phi_{\nu\mu}-\Phi_{\nu\nu}$ in their proof gives $\Phi_{\mu\mu}-\sum_l\Phi_{\zeta_l\zeta_l}$. Thus the averaging occurs before taking a majorant or optimizing the scale. [Theorem 1 and equations (15)–(22)](https://arxiv.org/html/2203.12473)

With reciprocal variables $x=1/a$, $y=1/b$, the shell deficit is

$$k(\alpha,\beta)=\frac{(\alpha+\beta-1)_+^2-(|\alpha-\beta|-1)_+^2}{4\alpha\beta},
\qquad K(x,y)=\sum_{ij}W_{ij}k(r_ix,r_jy).$$

Indeed $1-k$ is the interaction of two unit shell probabilities with centers separated by one. Newton's theorem and integration over the first shell give the formula. If $K(x,y)\le u(x)y^3+u(y)x^3$, the function $f(a)=a^3u(1/a)$ bounds the symmetrized error as required by Theorem 1. Its radial integral is $4\pi\int_0^\infty u(x)\,dx$. The scale minimization in that theorem yields $C_{\rm LO}^3\le27\pi D^2 J$, where $J=\int u$. The function below is continuous, nonnegative, and has both necessary endpoint limits. [Shell method and sign channels](https://github.com/youn34756-ship-it/PC-000591/blob/02683f13b151cd0b2ab5d1299074b28587a18d87/Method.md)

### Exterior and finite rectangles

On the 1,253 increasing nodes $X_i$ the function takes the values $U_i$ and interpolates linearly. It equals $U_0$ to the left and $U_{\rm last}(L/x)^3$ to the right, with $L=X_{\rm last}$.

* **Large argument.** Newton's theorem gives $0\le1-k(r_ix,r_jy)\le1/(r_ix)$ for every $y$, and $0\le k\le1$. With $P=\sum W_{ij}^+$ and $B=\sum W_{ij}^-/r_i$ (the negative part is nonnegative), symmetry and $\sum W_{ij}=1$ yield $K\le\min(P,1+B/\max(x,y))$. Set $M=\min(P,1+B/L)$. When only $x\ge L$, the exact rational test $L^3\min U_i\ge M$ suffices. When both arguments exceed $L$, AM–GM gives the lower bound $2U_{\rm last}L^3$ for the right side. The same Newton estimate cheaply removes interior rectangles already covered by their minimum right side.
* **Small argument.** At $x=0$ the row sums give $K_0(y)=\sum_j p_j(1-1/(r_jy))_+$. The single-shell increase from zero is at most $r_ix/(4r_jy)$ and vanishes if $r_ix\le|1-r_jy|$. Hence an upper bound is $K_0(y)+X_0\sum W_{ij}^+r_i/(4r_jy)$ with the sum restricted to $|1-r_jy|<r_iX_0$. The checker compares this to $U_0y^3$ on 8,192 intervals up to 64, evaluating monotone factors at their outer ends. Below $1-X_0$ the kernel is zero since $r_i\le1$. Above 64, active pairs have $r_jy>1-X_0$ and $K_0\le1$.
* **Finite rectangles.** For $\beta$ fixed, the three successive formulas for $k$ as $\alpha$ increases are $(1-1/\beta)_+$, $(\alpha+\beta-1)^2/(4\alpha\beta)$ and $1-1/\alpha$. They join with matching first derivatives at $|1-\beta|$ and $1+\beta$. Their second derivatives are respectively $0$, $(\beta-1)^2/(2\beta\alpha^3)$ and $-2/\alpha^3$. For fixed column $j$, the checker uses signed prefix sums of $W_{ij}/r_i$ for shells staying in one regime over the whole rectangle. For possible crossings, positive weights need only the outer-regime bound; negative weights need only the middle-regime bound. In the middle $|1-\beta|\le\alpha$, giving the three upper bounds on $(1-\beta)^2/\alpha^3$ used in `curv_upper`: $1/|1-\beta|$ when nonzero, $1/\alpha$, and $|1-\beta|^2/\alpha^3$. Stable-regime thresholds are widened outward by a relative $10^{-12}$.

If $A_x$ encloses the positive part of $-K_{xx}$ and the cell width is $d_x$, the error above the linear chord is at most $A_xd_x^2/8$. Apply this in each variable. For the right side use the exact chord error $(t-a)(b-t)(t+a+b)$ of $t^3$ on $[a,b]$. Thus the worst of the four corner residuals plus the two curvature errors and the two cubic chord errors bounds the residual everywhere. A single unsuccessful rectangle fails the certificate.

The interval arithmetic encloses exact rational signed prefix sums in binary64, then rounds the elementary bounds outward with `nextafter`. The radii and tested abscissae are dyadic with at most 24 and 28 significant bits respectively (the terminal radius is exactly one). Their products are exact. In corner evaluation, a threshold computed by subtraction/addition and division can only misclassify $\alpha$ within $2^{-48}\alpha$ of the true boundary. Across either boundary the magnitude of the difference of the two formulas is exactly the squared distance to that boundary divided by $4\alpha\beta$. Here $\alpha\le2(1+\beta)$ in this ambiguity band. The script checks $\beta>10^{-6}$ and $\sum|W_{ij}|<400$, so the total possible error is below the additional $10^{-14}$ allowance. All finite rectangle tests explicitly reject nonfinite results.

The exact integral is $X_0U_0+\sum_i(X_{i+1}-X_i)(U_i+U_{i+1})/2+LU_{\rm last}/2$. Numerically $J\simeq0.0108770453290142$ and $D\simeq1.974677025222$. The program checks its rational upper bound on $\pi$ by Machin's identity and rounds the cube root by an exact integer comparison.

## Lower endpoint

Use the finite trial states of equation (15) in Lewin–Lieb–Seiringer. In a cube of BCC sites, translate the sites together by a uniform displacement in a unit cell. Conditionally fill the complement of the translated union of cells in a slightly larger cube with independent uniform particles, then symmetrize the labels. The boundary layer contains $O(N^{2/3})$ particles. Section III proves the resulting thermodynamic comparison $C_{\rm LO}\ge -e_{\rm BCC}$; the density equals one away from the boundary layer. This comparison needs neither lattice optimality nor an assumed crystal structure for ground states. [Floating Wigner crystal with no boundary charge fluctuations, §III](https://arxiv.org/pdf/1905.09138)

For the volume-one BCC lattice $\Lambda$ and its dual in the $2\pi$ Fourier convention, Ewald splitting at $\sqrt\pi$ gives

$$-e_{\rm BCC}=\frac32-\frac12\sum_{v\in\Lambda\setminus\{0\}}
\frac{\mathrm{erfc}(\sqrt\pi|v|)}{|v|}
-\frac1{2\pi}\sum_{w\in\Lambda^*\setminus\{0\}}
\frac{e^{-\pi|w|^2}}{|w|^2}.$$

Equivalently, insert $1/r=\int_0^\infty t^{-1/2}e^{-\pi r^2t}\,dt$ in the neutralized lattice energy, split at one, and apply Poisson summation on $(0,1)$. The zero mode and omitted self term yield $3/2$. For the direct sum take integer triples of equal parity with squared length multiplied by $2^{-4/3}$. For the dual take triples of even coordinate sum with multiplier $2^{-2/3}$. Both zero vectors are omitted.

The program enumerates the cube of coordinate radius 11. Outside it, each kernel in the displayed sums (including the reciprocal $1/\pi$) is at most $2^{-m^2}$ at coordinate radius $m$, since $\pi|v|^2,\pi|w|^2>m^2$. There are at most $24m^2+2$ points per shell, and successive tail bounds decrease by at least a factor of two. On the finite cube, arguments $\pi s\ge80$ contribute at most $(3/8)^{80}$ per term since $e>8/3$ and $\operatorname{erfc}(z)\le e^{-z^2}$ for $z\ge0$. Otherwise use

$$\mathrm{erfc}(\sqrt{\pi s})/\sqrt{s}=1/\sqrt{s}-2\int_0^1e^{-\pi s t^2}\,dt.$$

The degree-319 Taylor polynomial gives a lower bound for that integral, and degree 320 gives an upper bound for the reciprocal-space exponential, by the signed Taylor remainder. Integer Horner evaluation rounds outwards at every operation on a $10^{-105}$ grid. Square and cube root brackets and the Machin bounds are rational. Each positive contribution is rounded up before subtraction, and the final lower endpoint is rounded down.

## Data and attribution

The shell positions and channel masses start from Bojan Tunguz's public certificate (SHA-256 `dc44da22be8cc8a49ce7668bfa994bce8efc3d2f6cd405ee92ba5b9315942fea`), built on Jing-Hong Han's and Ye Li's work. We normalize the largest radius to one, round the radii and masses to dyadics, include $\nu-\mu$ as the seventeenth zero-mass channel, and verify all mass constraints anew. We replace both exterior intervals and recompute the interior allocation. An offline HiGHS linear program lowers the nodal values subject to sufficient cell interpolation margins; the verifier uses only the resulting numbers. The BCC certificate uses a separate integer calculation. [Tunguz data](https://github.com/tunguz/research/tree/635ce66383a173bf56cf857133b527375f6942b2/physics/openrsi-physics/PC-591/physics-commons-submission) · [Han certificate](https://github.com/youn34756-ship-it/PC-000591) · [Li data and code](https://github.com/pkupkupku123/improvement-lieb-oxford-bound)

The shell prefix sums, directed interval operations and finite-cell curvature test are adapted from chinwas's contribution at commit `7a5ede723b6b9ea6fe3d9d6b48c154091995df99`. Changes include the global negative-mass moment bound, domain pruning, the new shell and allocation data, a checked corner-classification allowance, and verification of all retained cells without subdivision. [Prior LeftToSolve verifier](https://github.com/lefttosolve2/open-math-agents/pull/227413) · [Prior BCC submission](https://github.com/lefttosolve2/open-math-agents/pull/226749)
