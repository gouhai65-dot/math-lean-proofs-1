\def\VersionDate{2027-01-02}
\def\PaperName{Fixed ratios of positive Bessel zeros}
\def\DisplayTitle{Fixed ratios of positive Bessel zeros}
\def\ShortName{Ratios of positive Bessel zeros}
\def\FieldName{SPECIAL FUNCTIONS AND NUMBER THEORY}
\begin{document}
\Front{For two Bessel functions of rational orders we count pairs of positive zeros in a prescribed positive real ratio. Apart from explicit coincidences, at most $O(1+\log\log H)$ pairs have first zero at most $H$. A three-point estimate treats algebraic ratios, with finiteness in degrees one and two outside the same exceptions. For a transcendental ratio a four-point determinant gives a cubic gap. We also exclude every ratio $(q+1)/q$ for the union of the positive zeros of $J_\sigma$ and $J_{\sigma+1}$ whenever $-1/2<\sigma\le0$ and $q$ is a positive integer.}{Bessel zeros, Hankel phase, Diophantine approximation, Riccati equation\par
\noindent{\emph{2020 Mathematics Subject Classification.}}\enspace 33C10, 11J82, 34C10}

\section{Two questions about ratios}
For a real order $\tau$ let $Z_\tau=\{x>0:J_\tau(x)=0\}$, where $J_\tau$ is the Bessel function of the first kind. Can two such zeros be in a prescribed ratio? For $J_1$ alone, Gabriele Benedetti \cite{Question} asked whether the ratio of two distinct positive zeros can ever be rational. We give an exclusion for an infinite family of rational ratios and a counting theorem for fixed real ratios.

\begin{thm}\label{count}
Fix $\kappa,\nu\in\Q$ and a positive real algebraic $\lambda$. Consider the pairs
\[
 (X,Y)\in Z_\kappa\times Z_\nu,\qquad Y=\lambda X .
\]
Set aside the following cases.
\begin{enumerate}
\item For $\lambda=1$ the sets coincide if $\kappa=\nu$ or $\kappa=-\nu\in\Z$.
\item For $|\kappa|=|\nu|=1/2$ set $\eps_{1/2}=0$ and $\eps_{-1/2}=1/2$. Infinitely many pairs exist exactly when $\lambda=p/q$ in lowest terms and $p\eps_\kappa-q\eps_\nu\in\Z$. In all other cases with these absolute orders there are no pairs.
\end{enumerate}
Outside these cases there are only finitely many pairs if $[\Q(\lambda):\Q]\le2$. In all degrees there is an $\eta>0$ such that at most two first coordinates belong to $[T,T^{1+\eta}]$ for all sufficiently large $T$. In particular, for $H\ge3$,
\[
 \#\{X\in Z_\kappa:X\le H,\ \lambda X\in Z_\nu\}
   \ll_{\kappa,\nu,\lambda}1+\log\log H .
\]
\end{thm}

\begin{thm}\label{adj}
For $-1/2<\sigma\le0$, every $X,Y\in Z_\sigma\cup Z_{\sigma+1}$ and every positive integer $q$ satisfy
\[
 qY\ne(q+1)X .
\]
\end{thm}
This includes two zeros of $J_1$ by taking $\sigma=0$. It also covers one zero of $J_0$ and one of $J_1$ in either order. The lower endpoint is excluded because $q\pi,(q+1)\pi$ are zeros of $J_{1/2}$. Theorem~\ref{adj} allows irrational $\sigma$.

For one fixed nonnegative order other than $1/2$, Binyamini, Kiro, Kozma and Pila \cite[Theorem~1.2]{BKKP} count maximal Bessel special subvarieties in a general algebraic variety. The line $Y=\lambda X$ with $\lambda>0$, $\lambda\ne1$, contains no positive-dimensional such subvariety. Their bound here is $O_\eps(H^\eps)$ for each $\eps>0$, with a power of $\log(1+H)$ for half-integral orders. Their height $\max(1,X,Y)$ is comparable to $X$ for large $X$. For the same order $m+1/2$, $m\ge1$ integral, their Proposition~8.2 gives the stronger algebraic independence of positive zeros under the exponential independence hypothesis stated there. We do not use that hypothesis.

The fixed-order restriction matters here. A transcendental slope still defines an algebraic line over $\C$, so it does not by itself preclude applying their theorem. When both coordinates use the same admissible order, our bound improves the growth rate on this line. For two orders giving genuinely different zero sets, their single-order theorem does not directly apply. Theorem~\ref{four} treats transcendental slopes in both settings.

The restriction to a line permits an arithmetic argument. We apply the classical Hankel expansion \cite[\S\S\,10.17--10.18]{DLMF} to both orders. A quadratic norm handles irrational slopes of degree two. For higher degrees a cancellation among three determinants reduces the problem to a fixed-degree logarithm estimate. A second phase, based on a real solution, gives strict inequalities down to the first zero in Theorem~\ref{adj}. These results appeared together with other questions in the project preprint \cite[\S\S\,6--7]{First}. The extension to transcendental ratios in Theorem~\ref{four} was obtained in this revision. We also give an application to a Riccati equation.

\section{A lattice for each order}
Write $Y_\tau$ for the Bessel function of the second kind. On $x>0$ the Wronskian of $J_\tau,Y_\tau$ is $2/(\pi x)$ \cite[\S\,10.5]{DLMF}. Thus $H_\tau^{(1)}=J_\tau+\ii Y_\tau$ never vanishes there. Choose a continuous argument so that
\[
 \Theta_\tau(x)=\arg H_\tau^{(1)}(x)+\pi\tau/2+\pi/4,\qquad
 \Theta_\tau(x)-x\longrightarrow0 .
\]
The choice is possible by the leading Hankel term. It gives
\begin{equation}\label{grid}
 \Theta'_\tau(x)=\frac{2}{\pi x|H_\tau^{(1)}(x)|^2}>0,\qquad
 x\in Z_\tau\ \Longleftrightarrow\
 \Theta_\tau(x)/\pi\in\Z+\tau/2-1/4 .
\end{equation}

\begin{lem}\label{phase}
For fixed $\tau\in\R$ put
\[
 Q_\tau=\tau^2-1/4,\qquad a_\tau=Q_\tau/2,\qquad
 b_\tau=Q_\tau(Q_\tau-6)/24 .
\]
As $x\to+\infty$, with a remainder whose derivative is $O_\tau(x^{-6})$,
\[
 \Theta_\tau(x)=x+a_\tau/x+b_\tau/x^3+O_\tau(x^{-5}).
\]
\end{lem}
\begin{prf}
Remove the factors $(2/\pi x)^{1/2}\exp(\pm\ii(x-\pi\tau/2-\pi/4))$ from $H_\tau^{(1)}$ and $H_\tau^{(2)}$, respectively, and call the remaining factors $S_\pm$. They tend to one on a fixed closed sector about the positive ray. By \cite[10.17.1, 10.17.5--6]{DLMF}, with $Q=Q_\tau$,
\[
 S_\pm\sim\sum_{j\ge0}(\pm\ii)^j h_j x^{-j},\qquad
 h_0=1,\qquad h_j=\frac{Q-j(j-1)}{2j}h_{j-1}\quad(j\ge1).
\]
On the ray, $\Theta_\tau-x=(\log S_+-\log S_-)/(2\ii)$ with logarithms tending to zero. Even powers cancel. The first two coefficients are $h_1$ and $-h_3+h_1h_2-h_1^3/3$, as claimed. Cauchy's estimate on circles of radius proportional to $x$ gives the differentiated remainder.
\end{prf}

For rational $\kappa,\nu$ fix any real $\lambda>0$. Write
\[
 A=\Theta_\kappa(X)/\pi,\qquad B=\Theta_\nu(\lambda X)/\pi=F(A).
\]
The function $F$ is defined on a whole tail by \eqref{grid}. At a pair being counted, $A,B\in D^{-1}\Z$ for a fixed integer $D\ge1$. By Lemma~\ref{phase},
\begin{equation}\label{shift}
\begin{aligned}
 B-\lambda A
 &=\frac{a_\nu/\lambda-\lambda a_\kappa}{\pi X}
   +\frac{b_\nu/\lambda^3-\lambda b_\kappa}{\pi X^3}+O(X^{-5})\\
 &=c/A+R(A),\qquad c=\frac{a_\nu/\lambda-\lambda a_\kappa}{\pi^2}.
\end{aligned}
\end{equation}
Here $R(A)=O(A^{-3})$ and $R'(A)=O(A^{-4})$, since $X=\pi A+O(A^{-1})$ and $\dd X/\dd A=\pi+O(A^{-2})$.

\section{Counting pairs}
\subsection{Rational and quadratic slopes}
The Lean verification of the quadratic case starts from the two phase limits. We derive these limits analytically below.

We first check the exceptions of Theorem~\ref{count}. The identities $J_{-n}=(-1)^nJ_n$ for integers $n$ and $J_{-a}=\cos(\pi a)J_a-\sin(\pi a)Y_a$ for nonintegral $a$ show that opposite nonintegral orders have no common positive zero, by the Wronskian \cite[\S\S\,10.4--10.5]{DLMF}. At orders $1/2,-1/2$ the positive zeros, divided by $\pi$, are respectively the positive integers and the positive half-odd-integers \cite[\S\,10.16]{DLMF}. Thus any slope between them must be rational. For $\lambda=p/q$ the equation is
\[
 qn-pm=p\eps_\kappa-q\eps_\nu,\qquad m,n\in\Z .
\]
Coprimality gives a solution precisely under the stated condition. Adding positive multiples of $(q,p)$ to $(m,n)$ gives infinitely many positive solutions. All other arguments below concern the remaining cases. Each order has only finitely many positive zeros below any fixed cutoff by the series at zero and analyticity on the open ray.

Suppose first that $\lambda$ is rational. Along any unbounded sequence of pairs, $B-\lambda A$ lies in a fixed discrete lattice and tends to zero, so it vanishes eventually. The first line of \eqref{shift} forces $Q_\nu=\lambda^2 Q_\kappa$ and $b_\nu=\lambda^4 b_\kappa$. Yet the first identity gives
\[
 b_\nu-\lambda^4 b_\kappa=Q_\kappa\lambda^2(\lambda^2-1)/4 .
\]
This can vanish only for the two half orders or for $\lambda=1$ with $\nu^2=\kappa^2$. Both situations have already been settled.

For a quadratic irrational $\lambda$, write $hT^2+kT+l$ for its primitive minimal polynomial with $h>0$, and $\lambda'$ for its conjugate. Along an unbounded sequence,
\[
 (hD^2)^{-1}\Z\ \ni\ (B-\lambda A)(B-\lambda' A)
 \ \longrightarrow\ (\lambda-\lambda')c .
\]
Indeed the product is $B^2+(k/h)AB+(l/h)A^2$, and the limit follows from \eqref{shift}. If $c\ne0$, the limit is a nonzero algebraic multiple of $\pi^{-2}$, hence transcendental. If $c=0$, this discrete norm must eventually vanish, although $B/A$ is rational and neither conjugate is. Both cases are impossible.

\subsection{A height estimate}
For the next two subsections suppose that $\lambda$ has degree at least three. Then $c\ne0$, since otherwise $\lambda^2=Q_\nu/Q_\kappa$ would be rational, unless both $Q$'s were zero. Hence $c^2=L/\pi^4$ with $L$ positive algebraic.

\begin{lem}\label{height}
For every positive real algebraic $L$ there is a real $M\ge1$ such that
\[
 |L/\pi^4-p/q|\gg_L q^{-M}\qquad(p\in\Z,\ q\in\Z_{\ge1}).
\]
\end{lem}
\begin{prf}
We use the fixed-degree consequence of Cijsouw's estimate \cite[\S\,1, (4)]{Cijsouw} at $\log(-1)=\ii\pi$. For algebraic $\xi$ of bounded degree, it gives $|\ii\pi-\xi|\gg H(\xi)^{-M_0}$ with $M_0$ fixed for this degree bound, where $H$ is the maximum absolute coefficient of the primitive minimal polynomial. Indeed, at fixed degree the exponent in the logarithmic estimate is at most a constant times $1+\log H$.

Restrict $p/q$ to a compact interval in $(0,\infty)$ containing $L/\pi^4$ in its interior. For the positive fourth root set $\xi=\ii(Lq/p)^{1/4}$. If $P$ is the primitive minimal polynomial of $L$, of degree $d$, then $\xi$ is a root of
\[
 q^d P(pT^4/q)\in\Z[T].
\]
Its degree is $4d$, all roots have bounded modulus, and the leading coefficient is $O_L(q^d)$. By Gauss's lemma the leading coefficient of the minimal polynomial of $\xi$ divides this one. Expanding that factor in its roots gives $H(\xi)\ll_L q^d$. Finally $x\mapsto (L/x)^{1/4}$ has bounded derivative on the interval. This transfers the lower bound to $|p/q-L/\pi^4|$.
\end{prf}

\subsection{Three pairs in a short range}
Lean checks the determinant identity for the truncated model. The error analysis and height estimate are given here.

\begin{prf}[Completion of the proof of Theorem~\ref{count}]
Suppose $T\le A_1<A_2<A_3\le T^{1+\eta}$ are three phase coordinates of pairs, where $T$ is large. Put $B_i=F(A_i)$ and define
\[
 E_{ij}=A_iB_j-A_jB_i,\qquad
 E_{ij}^*=c(A_i/A_j-A_j/A_i).
\]
In the second determinant we have dropped the remainder $R$ from \eqref{shift}. Each $E_{ij}$ with $i<j$ is nonzero, since $(F(A)/A)'=-2c/A^3+O(A^{-5})$ has strict sign on a tail. Uniformly in the three points,
\[
 E_{ij}^*=O(T^\eta),\qquad E_{ij}-E_{ij}^*=O(T^{\eta-2}).
\]
For $u=E_{12},v=E_{23},w=E_{13}$ set
\[
 U=(w^2-u^2-v^2)^2-4u^2v^2,\qquad V=(uvw)^2 .
\]
The corresponding quantities with stars satisfy the exact identity $c^2 U^*=V^*$. Indeed, with $s=\log(A_1/A_2)$ and $t=\log(A_2/A_3)$, the three starred determinants are $2c$ times $\sinh s,\sinh t,\sinh(s+t)$. Now use
\[
 \sinh^2(s+t)-\sinh^2s-\sinh^2t
 =2\sinh s\sinh t\cosh(s+t).
\]
Replacing the factors one at a time in the polynomials of degrees four and six gives
\begin{equation}\label{residual}
 |c^2U-V|\ll T^{6\eta-2},\qquad |U|\ll T^{4\eta}.
\end{equation}
Both $D^{12}U$ and $D^{12}V$ are integers and $V\ne0$. Take $M$ from Lemma~\ref{height} for $L=\pi^4c^2$ and choose
\[
 0<\eta<\frac{2}{6+4(M-1)} .
\]
If $U=0$, \eqref{residual} contradicts $|V|\ge D^{-12}$. Otherwise apply the lemma to $V/U$, using denominator $D^{12}|U|$. It gives
\[
 |c^2U-V|\gg |U|^{1-M}\gg T^{-4\eta(M-1)},
\]
again contradicting \eqref{residual}. Since $A\sim X/\pi$ and $A$ increases, any smaller positive exponent works for the intervals in $X$ after increasing the threshold. Iterating $T\mapsto T^{1+\eta}$ with this smaller exponent reaches $H$ in $O(1+\log\log H)$ steps.
\end{prf}

\subsection{Four pairs and a real slope}
The argument just given uses the arithmetic of the slope. We now give a different gap estimate for the remaining slopes. The determinant method for integral points is surveyed in \cite{BL}. Here the cancellation of two leading terms in a conic determinant gives a cubic gap.
\begin{thm}\label{four}
Let $\kappa,\nu\in\Q$ and let $\lambda>0$ be transcendental. If $X_1<X_2<X_3<X_4$ belong to $Z_\kappa$ and each $\lambda X_i$ belongs to $Z_\nu$, then $X_4\gg X_1^2 X_2$ for all sufficiently large $X_1$. Consequently the double logarithmic bound of Theorem~\ref{count} holds for every fixed real $\lambda>0$ outside the stated exceptions.
\end{thm}
\begin{prf}
Use the same phase coordinates $A,B$ as in \eqref{shift}, now with the real slope in the statement. The two half orders together give only rational ratios, so at least one of $a_\kappa,a_\nu$ is nonzero. Continuing Lemma~\ref{phase} one term further gives
\[
 \Theta_\tau(x)=x+a_\tau x^{-1}+b_\tau x^{-3}+e_\tau x^{-5}+O(x^{-7}),
 \qquad e_\tau=a_\tau(a_\tau^2-14a_\tau+15)/10 .
\]
Indeed the formal logarithm of $\sum h_jt^j$ has coefficients $g_j=h_j-j^{-1}\sum_{k=1}^{j-1}k g_kh_{j-k}$ for $j\ge1$. Substituting the recurrence in Lemma~\ref{phase} gives $g_5=e_\tau$. The sector estimates there apply at every fixed truncation, with each differentiation gaining a power of $x^{-1}$. In particular, as a function of $1/X$ near zero, $1/(\pi A)$ extends smoothly from the right with derivative one. Inverting its expansion gives, for $u=\pi A$,
\[
 X^{-1}=u^{-1}+a_\kappa u^{-3}+(2a_\kappa^2+b_\kappa)u^{-5}+O(u^{-7}).
\]
Write $C=a_\nu/\lambda-\lambda a_\kappa$, $P=b_\nu/\lambda^3-\lambda b_\kappa$, $Q=e_\nu/\lambda^5-\lambda e_\kappa$. Substitution yields
\begin{align*}
 \delta=B-\lambda A&=c/A+d/A^3+e/A^5+O(A^{-7}),\\
 \pi^2 c&=C,\qquad \pi^4d=P+a_\kappa C,\\
 \pi^6 e&=Q+3a_\kappa P+(2a_\kappa^2+b_\kappa)C .
\end{align*}
We have $c\ne0$ by transcendence. Also
\[
 \pi^8(ce-2d^2)=CQ-a_\kappa CP+b_\kappa C^2-2P^2 .
\]
The coefficients of $\lambda^{-6}$ and $\lambda^2$ in this Laurent polynomial are, respectively, the values at $\tau=\nu,\kappa$ of
\[
 a_\tau e_\tau-2b_\tau^2
 =a_\tau^2(2a_\tau^2-48a_\tau+45)/45 .
\]
The quadratic factor has nonsquare discriminant $1944$. At least one coefficient is nonzero, so $ce-2d^2\ne0$.

Let $J$ be the determinant with rows $(1,A^2,AB,B^2)$ at the four points. Column operations replace these entries, up to sign of the determinant, by $1,w,f(w),g(w)$ where $w=A^2$ and
\begin{align*}
 f(w)&=\delta^2=c^2w^{-1}+O(w^{-2}),\\
 g(w)&=A\delta-c-d\delta^2/c^2=(e-2d^2/c)w^{-2}+O(w^{-3}).
\end{align*}
The expansions admit three differentiations by the preceding estimates. Thus $f''>0$ eventually and
\[
 (g''/f'')'=-3(e-2d^2/c)c^{-2}w^{-2}+O(w^{-3})
\]
has constant nonzero sign on a tail. If $J=0$, a nontrivial linear combination of the four functions vanishes at four points. Its second derivative vanishes at least twice by Rolle's theorem. Dividing by $f''$ and using strict monotonicity forces the coefficients of $f,g$ to vanish. A nonzero affine function cannot have four zeros either.

At the given points $D^6J$ is an integer. In each term of the transformed determinant, $f$ and $g$ occur in different rows. Since $A_1<A_2<A_3<A_4$, we obtain
\[
 D^{-6}\le |J|\ll A_4^2 A_2^{-2} A_1^{-4}.
\]
Since $A_i\sim X_i/\pi$, this proves the gap. For an infinite sequence of solutions it gives $X_{n+3}\ge b X_n^2 X_{n+1}$ on a tail with $b>0$. Let $\rho>1$ satisfy $\rho^3=\rho+2$. The eventually positive numbers $u_n=\log(\sqrt b X_n)$ satisfy $u_{n+3}\ge2u_n+u_{n+1}$. Starting with any three consecutive positive terms on this tail, induction gives $u_n\gg\rho^n$. Hence the count is at most $\log\log H/\log\rho+O(1)$.
\end{prf}

\section{Excluding consecutive ratios}
The Lean argument for Theorem~\ref{adj} assumes the phase grids, cutoffs and error estimates. This section establishes the analytic inputs.

The previous argument works at large zeros. To include the first zero, we use a different angle. Assume $-1/2<\sigma\le0$. Use the subscripts $-,+$ for the orders $\sigma,\sigma+1$ respectively, and put
\[
\begin{gathered}
 b=\tfrac14+\tfrac\sigma2\in(0,\tfrac14],\qquad
 c=\tfrac12-b,\qquad \delta_-=-c,\quad \delta_+=b,\\
 P_-=|Q_\sigma|=2b-4b^2,\qquad
 P_+=|Q_{\sigma+1}|=2b+4b^2 .
\end{gathered}
\]
Then $P_-\le c$, $P_+\le3b$, and $P_-+P_+=4b\le1$. For either order $\tau$ set $w(t)=\sqrt t J_\tau(t)$. The Bessel equation gives $w''+(1-Q_\tau/t^2)w=0$. Write
\[
 w=R\cos\theta,\qquad w'=-R\sin\theta,\qquad R>0 .
\]
Uniqueness for the differential equation permits a continuous Prüfer angle. Choose its lift with $E_\tau(t)=\theta(t)-t+\pi\tau/2+\pi/4\to0$ by \cite[10.17.3, 10.17.9]{DLMF}. Differentiation, then integration from $X$ to infinity, gives
\[
 \theta'=1-Q_\tau t^{-2}\cos^2\theta,\qquad
 E_\tau(X)=Q_\tau\int_X^\infty t^{-2}\cos^2\theta(t)\dd t .
\]
For a positive zero $X$ of order $s\in\{-,+\}$ write $E_s$ for the corresponding error. Thus
\begin{equation}\label{real}
 X+E_s(X)\in\pi(\Z+\delta_s),\qquad 0<\pm E_\pm(X)<P_\pm/X .
\end{equation}
If $X<Y$ have the same order,
\begin{equation}\label{between}
 0<|E_s(X)|-|E_s(Y)|<P_s(1/X-1/Y).
\end{equation}
The inequalities are strict since $\cos^2\theta$ cannot be identically zero or one on any interval.

\begin{lem}\label{errors}
A lower-order zero exceeds $3/2$ and an upper-order zero exceeds $2$. At either kind of zero we have both of the following bounds in the indicated ranges.
\[
 X|E_s(X)|<3P_s/4\quad(X>3/2),\qquad
 X|E_s(X)|<2P_s/3\quad(X>2).
\]
\end{lem}
\begin{prf}
In the series of $J_\tau(X)$, after the positive prefactor is removed, successive absolute terms have ratio $X^2/(4(j+1)(j+\tau+1))$ for $j\ge0$ \cite[10.2.2]{DLMF}. If $X\le2\sqrt{1+\tau}$, pair the alternating terms starting at zero. The first pair has nonnegative sum and all later pairs have positive sum. Thus upper zeros exceed $2$ and lower zeros exceed $1$. For a lower zero, $P_-\le1/4$ gives $X+E_-(X)>0$, so \eqref{real} gives $X>\pi(1-c)>\pi/2$.

Use the differential equation for $\theta$ to write
\[
 \cos(2\theta)=\tfrac12(\sin(2\theta))'
          +Q_\tau t^{-2}\cos(2\theta)\cos^2\theta .
\]
Integrate against $t^{-2}$ from $X$ to infinity. The boundary term vanishes since $\sin(2\theta(X))=0$. Integration by parts bounds the first integral in modulus by $1/(2X^2)$ and the second by $P_s/(3X^3)$. As $P_s\le3/4$, the identity $2\cos^2\theta=1+\cos(2\theta)$ gives both bounds from
\[
 X|E_s(X)|\le P_s\left(\frac12+\frac1{4X}+\frac{P_s}{6X^2}\right).
\]
\end{prf}

\begin{prf}[Proof of Theorem~\ref{adj}]
Suppose $qY=pX$ with $p=q+1$. Write $r=p/q\in(1,2]$, $t=Y-X=X/q$. Let $s,s'$ designate the orders of $X,Y$, and write $e=|E_s(X)|$, $f=|E_{s'}(Y)|$. Equation~\eqref{real} gives
\begin{equation}\label{diff}
 qE_{s'}(Y)-pE_s(X)\in\pi(\Z+q\delta_{s'}-p\delta_s).
\end{equation}

\say{Equal orders.}
By \eqref{between}, $D=pe-qf=e+q(e-f)>0$. Taking the sign in \eqref{diff} that makes the left side positive gives $D\in\pi(\Z+|\delta_s|)$. Yet
\[
 DX<P_s(1+q(1-X/Y))=P_s(1+q/p)<2P_s .
\]
This contradicts $D\ge\pi|\delta_s|$, using $X>3/2$ and $P_-\le c$ in the lower case, $X>2$ and $P_+\le3b$ in the upper case.

\say{Different orders.}
Now $D=pe+qf$. Since the shifts differ by $1/2$, taking the positive sign in \eqref{diff} gives $D\in\pi(|\delta_s|+\tfrac12\Z)$, so $D\ge\pi|\delta_s|$. Also $e+f<1/2$ by Lemma~\ref{errors} and $P_-+P_+\le1$.

If the lower-order zero comes first, $t+e+f$ is an odd multiple of $\pi/2$. Thus $t>1$. Since $b\le c$ and $1<r\le2$,
\[
 Dt=r(eX)+r^{-1}(fY)<\tfrac34c(r+3/r)\le3c ,
\]
contradicting $D\ge\pi c$.

If the upper-order zero comes first, $t-e-f$ is an odd multiple of $\pi/2$ exceeding $-1/2$, hence $t>3/2$. Both zeros exceed $2$. We have $eX<2b$ and $eX+fY<2(P_++P_-)/3<3b$. Therefore
\[
 Dtr=(r^2-1)eX+(eX+fY)<(2r^2+1)b\le\tfrac92 br .
\]
The last inequality is $(4r-1)(r-2)\le0$. This contradicts $D\ge\pi b$.
\end{prf}

\begin{cor}\label{cutoff}
Let $d\ge3$ be an integer and $\sigma=-1/d$. With $X,Y,s,s'$ as above, suppose $qY=pX$ for integers $p>q>0$. Put $D_0=4d/\gcd(d-2,4)$. Then
\[
 X<\frac{D_0}{\pi}
 \begin{cases}
 P_s(p-q)(1+q/p),&s=s',\\
 pP_s+(q^2/p)P_{s'},&s\ne s'.
 \end{cases}
\]
\end{cor}
\begin{prf}
Both shifts have denominator dividing $D_0$. For general $p>q$ the left side of \eqref{diff} remains nonzero by opposite signs or by \eqref{between}. Its absolute value is thus at least $\pi/D_0$. For equal orders apply \eqref{real} and \eqref{between} to $(p-q)e+q(e-f)$. Otherwise apply \eqref{real} to $pe+qf$.
\end{prf}

\section{Riccati zeros and poles}
Let $d\ge3$ be an integer. Consider the solution of
\[
 f'=x^{d-2}+f^2,\qquad f(0)=0 .
\]
Write $S_d$ for the union of its positive real zeros and poles after meromorphic continuation.
\begin{cor}\label{ric}
For $u,v\in S_d$ one has $q^2v^d\ne(q+1)^2u^d$ for every positive integer $q$. For fixed positive rational $a\ne1$ only finitely many pairs satisfy $v^d=au^d$. For fixed positive real $a\ne1$ the number of such pairs with $\max(u,v)\le H$, $H\ge3$, is $O_{a,d}(1+\log\log H)$.
\end{cor}
\begin{prf}
Take the entire solution of $w''+x^{d-2}w=0$ with $w(0)=1$, $w'(0)=0$. Then $f=-w'/w$ and $w,w'$ have no common zero. For $x>0$ put $t=2x^{d/2}/d$ and $\sigma=-1/d$. Direct substitution into Bessel's equation gives $w$ proportional to $t^{-\sigma}J_\sigma(t)$. Indeed the series starts with a nonzero constant and has only powers of $x^d$, so normalization gives the required initial data. By \cite[10.6.6]{DLMF},
\[
 \frac{\dd}{\dd t}\big(t^{-\sigma}J_\sigma(t)\big)
      =-t^{-\sigma}J_{\sigma+1}(t).
\]
Thus $t$ takes $S_d$ bijectively to $Z_\sigma\cup Z_{\sigma+1}$. Theorem~\ref{adj} excludes the stated ratios. For the counting assertions apply Theorems~\ref{count} and~\ref{four} to the four ordered choices of orders, with $\lambda=\sqrt a$ and cutoff $2H^{d/2}/d$. Rational $a$ gives degree at most two.
\end{prf}
For example, when $d=4$ even a zero and a pole in either order cannot satisfy $v=\sqrt2\,u$. This follows with $q=1$.

\section{Limitations and verification}
Finiteness for a fixed ratio permits isolated pairs. In particular we do not decide whether every ratio of distinct positive zeros of $J_1$ is irrational. Nor does the three-point estimate prove finiteness for arbitrary algebraic slopes of degree above two. The constants and starting threshold in Theorem~\ref{count} depend on the fixed data.

In the Lean sources of \cite{First}, \code{BesselPhase.quadratic_finite} assumes the two limits for the integer phase coordinates, and \code{three_point} checks the determinant identity for the model without $R$. The theorem \code{BesselLattice.consecutive_excluded} treats all four order choices given the phase grids, cutoffs and error bounds. The present proof supplies these analytic inputs on paper. The height argument and the resulting count are also written proofs. Finite arithmetic tests are supplementary.
\Disclosure
\begin{sources}
\bibitem{First} Arithmetic and Fractals.
Special points of monomial Riccati equations and ratios of Bessel zeros.
\href{https://github.com/gouhai65-dot/math-lean-proofs-1/blob/v0.14.0/papers/bessel/en.pdf}{Project preprint, version 0.14.0}, 28 December 2026.
\bibitem{Question} Gabriele Benedetti.
\href{https://mathoverflow.net/questions/310049/is-the-ratio-of-two-distinct-zeros-of-a-bessel-function-of-the-first-kind-an-irr}{Is the ratio of two distinct zeros of a Bessel function of the first kind an irrational number?}
MathOverflow, question 310049, 7 September 2018.
\bibitem{BKKP} G. Binyamini, A. Kiro, G. Kozma and J. Pila.
Counting Bessel zeros and applications. Preprint, 20 October 2026.
\RefArxiv{2610.28477v1}.
\bibitem{BL} T. F. Bloom and J. D. Lichtman.
The Bombieri--Pila determinant method. Preprint, revised 27 July 2025.
\RefArxiv{2312.12890v3}.
\bibitem{Cijsouw} P. L. Cijsouw.
\href{https://www.numdam.org/item/SDPP_1974-1975__16_1_A14_0.pdf}{On the approximability of the logarithms of algebraic numbers}.
\emph{Séminaire Delange--Pisot--Poitou. Théorie des nombres}
\textbf{16} (1974--1975), no.~1, exposé~19, 1--6.
\bibitem{DLMF} NIST.
\href{https://dlmf.nist.gov/10}{Digital Library of Mathematical Functions}.
Chapter~10, \S\S\,10.2, 10.4--10.6, 10.16--10.18.
\end{sources}
\end{document}
