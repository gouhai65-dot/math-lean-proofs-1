\def\VersionDate{2027-01-02}
\def\PaperName{Divisor constraints on rational exponential inversions}
\def\DisplayTitle{Divisor constraints on rational\\exponential inversions}
\def\FieldName{TRANSCENDENCE THEORY}
\def\ShortName{Rational exponential inversions}
\newcommand{\ac}{\operatorname{acl}}
\newcommand{\tr}{\operatorname{trdeg}}
\newcommand{\ord}{\operatorname{ord}}
\newcommand{\prof}{\mathcal D}
\begin{document}
\Front{Consider successive adjunctions of solutions of $e^w=S(w)$, where the rational function $S$ may use all previously obtained numbers. Assume the numerical Schanuel inequality. For targets on distinct rational lines, a step can make at most one new target algebraic. The signed orders of the finite zeros and poles at that step must agree with those of the target up to a common rational factor. This gives an exact matching criterion when each step allows specified classes of orders. It also gives the minimum number of inversions under a bound on the number of distinct finite zeros and poles. In particular arbitrary nesting of ordinary Lambert functions cannot recover an omitted positive solution of $\tan x=x$ from the others.}{algebraic independence, exponential equations, Lambert functions, divisors\par
\smallskip\noindent{\emph{2020 Mathematics Subject Classification.}}\enspace 11J81, 33E30}

\section{Admissible inversions and the matching criterion}
Suppose that a tower of extensions admits a different class of inverse functions at each step. Can the target values become algebraically dependent over an intermediate field while each remains transcendental over it? For the rational exponential equations considered here, the first algebraic dependence forces one target to lie in the enlarged field. Comparing divisors at this step determines the signed multiplicities up to a common factor.

Write $k=\overline{\Q}\subset\C$. The sole transcendence input in this paper is the following hypothesis for every finite complex tuple $x$, with coordinatewise exponentiation,
\begin{equation}\label{sc}
 \tr_k k(x,e^x)\ge\dim_{\Q}\langle x\rangle_{\Q}.
\end{equation}
We use \eqref{sc} as a hypothesis throughout. Taking a rational basis and clearing denominators shows its equivalence to the independent-tuple formulation. A target is a nonzero complex number $z$ supplied with a nonconstant rational function $R_z\in k(T)$ such that $e^z=R_z(z)$ at a regular point. The set $B$ of initially given numbers consists of targets too. For $z\in Z$ we require the lines $\Q z$ to be distinct and different from all lines represented by $B$.

For $S\in\C(T)^\times$ form the multiset $D(S)$ of nonzero orders $\ord_a S$ for $a\in\C$. A zero contributes a positive integer and a pole a negative integer. Cancel common factors first and omit infinity. Write $\sigma(S)=|D(S)|$. Identify two such multisets when one is a common nonzero rational multiple of the other and denote the resulting class by $\prof(S)$. Thus $T(T-1)$ and $1/(T(T-1))$ have the same class, while $T/(T-1)$ has a different class.

Start with $k$ and $B$. Ordinary operations are field operations, algebraic adjunctions in $\C$, the exponential and every logarithm of a nonzero number. In addition there are $s$ ordered inversion steps. At step $j$ one may leave the field unchanged or adjoin a solution of
\begin{equation}\label{op}
 e^w=S(w),\qquad S\in K(T)^\times,\qquad\prof(S)\in A_j ,
\end{equation}
where $K$ is the available field and $A_j$ is a prescribed set of classes. Arbitrary finite strings of ordinary operations may intervene. All evaluations must be defined. We allow the choice of any solution, without assuming a means of identifying a branch algorithmically.

\begin{thm}\label{main}
A finite $Z$ can be obtained in one construction if and only if there is an injection
\[
 \iota:Z\longrightarrow\{1,\ldots,s\},\qquad
 \prof(R_z)\in A_{\iota(z)}\quad(z\in Z).
\]
After every prefix, the targets still transcendental over the available field are jointly algebraically independent over it. If every step permits precisely the functions with $\sigma(S)\le h$, the minimum number of inversions is $|Z|$ when all $\sigma(R_z)\le h$, and recovery is impossible otherwise.
\end{thm}

Generalized Lambert inverses occur in Mez\H{o} and Baricz \cite[Section 2]{MB}. Henriksson \cite[Theorem 1 and Lemma 4]{Hen} gives the initial independence and ordinary closure transfer in a mixed-curve setting. Chen \cite[Paper 2, Theorem 11.2]{Chen} treats $z(e^z+r)=f$ for $r,f\in k^\times$ over the field allowing ordinary Lambert functions. The proof below uses the first occurrence and divisor comparisons of his Proposition 11.3 and Section 11.4. The uniform support threshold and the tangent example appeared in \cite[Theorem 41.4 and Corollary 41.5]{AF}. We track every prefix and every signed order to treat heterogeneous restrictions in a single construction.

\section{Independence and the first relation}
For a subset $U$ of $\C$, write $\ac(U)$ for the algebraic closure of $k(U)$ inside $\C$. For a finite-dimensional rational subspace $M$ put $K_M=\ac(M,e^M)$. Choosing a basis does not change this field, because the exponential of a rational linear combination becomes a Laurent monomial after taking a positive integral power.

\begin{lem}\label{initial}
Any finite list of targets on distinct rational lines is algebraically independent over $k$.
\end{lem}
\begin{prf}
A rationally independent list has this property by \eqref{sc}, since its exponentials are rational functions of its entries. If a minimal rational dependence exists, express one target $u$ as $\sum_{i=1}^r c_i z_i$ with all $c_i\in\Q^\times$ and the $z_i$ rationally independent. The case of a single summand is excluded by the hypothesis on lines. Choose a positive integer $d$ clearing the denominators. Exponentiation and algebraic independence give the identity
\[
 R_u\Big(\sum_i c_i T_i\Big)^d=\prod_i R_{z_i}(T_i)^{dc_i}.
\]
Every nonconstant rational function has a finite zero or pole over an algebraically closed field. Such a point $a$ for $R_u$ yields the irreducible linear factor $\sum_i c_iT_i-a$ with nonzero order on the left. Each factor on the right depends on a single variable. Unique factorization gives a contradiction.
\end{prf}

It suffices first to work with finite $B$ and $Z$. Retain a single representative of each line in $B$, since the rest are rational multiples. Start with $M=\langle B\rangle_\Q$ and keep the current field algebraically closed. By Lemma~\ref{initial}, $\tr_k K_M=\dim_\Q M$ and $Z$ is algebraically independent over $K_M$. Indeed the two lists together are independent and passing to an algebraic extension of the base preserves transcendence degree.

At an exponential step use $w\in K_M$, at a logarithm step use $e^w\in K_M$, and otherwise use \eqref{op}. Replace $M$ by $M'=M+\Q w$. Both endpoints are then available, and the new field after algebraic closure is $K_{M'}$. When $w\in M$ nothing changes. Otherwise the transcendence degree increases by at most one by the step rule and by at least one by \eqref{sc}. In particular the equality with dimension persists.

\begin{lem}\label{step}
Suppose $U\subseteq Z$ is algebraically independent over $K_M$ and becomes dependent over $K_{M'}$. Then the step is a nonconstant inversion. There is exactly one $z\in U$ in $K_{M'}$. We have
\[
 w=b+cz,\qquad b\in M,\quad c\in\Q^\times,\qquad D(S)=cD(R_z).
\]
The family $U\setminus\{z\}$ stays independent over $K_{M'}$.
\end{lem}
\begin{prf}
The entries of $U$ are rationally independent modulo $M$ by algebraic independence over the previous field. If they were still independent modulo $M'$, applying \eqref{sc} to a basis of $M'$ together with $U$ would give
\[
 \dim_\Q M'+|U|\le\tr_k K_{M'}(U)=\dim_\Q M'+\tr_{K_{M'}} K_{M'}(U),
\]
since $e^U\subset k(U)$. This contradicts dependence. Consequently $w=b+\sum_i c_i z_i$ with $b\in M$, a nonempty sublist of $U$ and nonzero rational $c_i$. In particular $w\notin K_M$, ruling out an exponential step. Represent a logarithm by a constant $S$. Clearing denominators as before gives an identity over $K_M$,
\begin{equation}\label{factor}
 S\Big(b+\sum_i c_i T_i\Big)^d=e^{db}\prod_i R_{z_i}(T_i)^{dc_i}.
\end{equation}
All denominators evaluate to nonzero numbers and $e^{db}\in K_M$. The right side is nonconstant. The factor argument of Lemma~\ref{initial} forces a single index. Thus $z=(w-b)/c\in K_{M'}$. At each finite $a$, taking orders in \eqref{factor} yields $\ord_{b+ca}S=c\ord_a R_z$. The affine map is bijective. Finally the rational rank of $U$ drops by exactly one modulo $M'$, since the base enlarged by one dimension and contains $z$. The remaining entries are independent modulo $M'$, so the same transcendence-degree argument applies to them.
\end{prf}

\begin{prf}[Proof of Theorem~\ref{main}]
Initially the list consists of every target in $Z$. At each loss of independence delete just the entry in Lemma~\ref{step} and match it to this inversion. Ordinary steps cannot cause a deletion. This proves necessity and the prefix assertion, since taking algebraic closure records exactly which entries have become algebraic. Conversely, at each matched step use $S=R_z$ and choose $w=z$. This proves sufficiency and gives the minimum for uniform bounds. If $B$ is infinite, every finite construction and every polynomial relation after any prefix uses only finitely many initial numbers, including those needed to witness algebraicity. Apply the finite argument to that list.
\end{prf}

\section{Consequences and limits}
\begin{cor}\label{closure}
Allow arbitrary finite repetition of inversions from a fixed set $A$ of classes. Over the resulting field generated from $B$, all targets in $Z$ with class outside $A$ are algebraically independent, even for infinite $Z$.
\end{cor}
\begin{prf}
Constructions concatenate because extending the coefficient field changes no order. Every proposed relation uses finitely many coefficients, so Lemma~\ref{step} applies to a single construction containing them all. No target in that relation can be deleted.
\end{prf}

The class of a single finite order gives exactly ordinary Lambert inversion in the presence of ordinary operations. Define the values of $W(a)$ by $u e^u=a$. For a nonzero argument take $S(T)=a/T$, while $W(0)$ contributes only zero. Conversely $S(T)=c(T-b)^m$ for $m\in\Z\setminus\{0\}$. The solutions are
\[
 w=b-mW(-v/m),\qquad v^m=e^b/c.
\]
Indeed $v=(w-b)e^{-(w-b)/m}$ gives both directions, allowing all choices. This equivalence uses a single inversion. For example, $z(e^z+r)=f$ has orders $+1,-1$ when $r,f\in k^\times$. The same argument rules out towers of polynomial inversions of arbitrary degrees for this target, since polynomial divisors have only positive finite orders. This last exclusion concerns $e^w=S(w)$ with polynomial $S$. It does not apply to arbitrary equations polynomial in both $w$ and $e^w$.

For a positive root $x$ of $\tan x=x$, put $z=2\ii x$. Dividing the two Euler identities gives
\[
 e^z=R(z),\qquad R(T)=\frac{2+T}{2-T}.
\]
Here $\cos x\ne0$ and $2-z\ne0$. If $qz$ is also such an argument, $q\in\Q_{>0}$, then $R(qT)^d=R(T)^{dq}$ for $d>0$ clearing denominators, by Lemma~\ref{initial} for the singleton. Comparing poles gives $q=1$. Thus Corollary~\ref{closure} applies with any complementary set of roots given, after scaling by $2\ii$. Even all ordinary Lambert values and all polynomial inversions together leave the omitted roots independent. With at most two finite zeros and poles allowed, precisely $r$ inversions are needed to recover any specified $r$ omitted positive roots. The zero root and pairs of opposite roots cannot be included in this count.

The count assigns zero cost to ordinary operations and applies only to finite expressions. Requiring a prescribed branch or fixed coefficients can invalidate the direct construction. The argument is a written proof under \eqref{sc}. The archived Lean library verifies the ordinary-closure tangent result with a separate replay of the numerical input. The supplement \code{Matching.lean} verifies the extraction of an injection from the single-entry and compatibility conditions, the resulting cardinal bound and the sign obstruction for integer orders. The field argument and identity \eqref{factor} remain written proofs.
\Disclosure
\begin{sources}
\bibitem{AF} Arithmetic and Fractals.
Independence over Liouvillian numbers and the cost of exponential systems.
Project preprint, v0.15.0 (29 December 2026), Section 41.
\bibitem{Chen} Jingzhi Chen. Algebraic independence and convergence radii for exponential equations and Lambert inverses.
In \emph{Seven Papers in Number Theory and Analysis}, paper 2, v1.1 (2026), pp.~19--20. \DOI{10.5281/zenodo.25453093}.
\bibitem{Hen} Adam Henriksson. Algebraic relations among roots on the exponential graph.
Preprint, v1 (2026), record titled \emph{roots}. \DOI{10.5281/zenodo.25138081}.
\bibitem{MB} István Mező and Árpád Baricz. On the generalization of the Lambert $W$ function with applications in theoretical physics. \RefArxiv{1408.3999v2} (2015).
\end{sources}
\end{document}
