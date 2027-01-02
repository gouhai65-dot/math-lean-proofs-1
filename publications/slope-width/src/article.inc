\def\VersionDate{2027-01-02}
\def\PaperName{The minimum width of exponential systems for zeros with algebraic frequencies}

\def\DisplayTitle{The minimum width of exponential systems\\for zeros with algebraic frequencies}
\def\ShortName{Algebraic frequencies and minimum width}
\def\FieldName{TRANSCENDENCE THEORY}
\newcommand{\td}{\operatorname{trdeg}}
\newcommand{\ac}{\operatorname{ac}}
\newcommand{\Span}{\operatorname{span}_{\Q}}
\newcommand{\SC}{\mathrm{SC}}
\newcommand{\K}{\overline{\Q}}
\begin{document}
\Front{Let $f(z)=\sum_a p_a(z)\ee^{az}$ have algebraic frequencies and algebraic polynomial coefficients. Suppose its Laurent polynomial is irreducible, with at least two frequencies and some nonconstant coefficient. Assuming the complex Schanuel inequality, we show that each nonzero root requires exactly $\dim_{\Q}\langle a-a'\rangle$ simultaneous unknowns in an isolated exponential system, even with arbitrarily many auxiliary steps. For several zeros the costs add in a single system after identifying algebraic multiples. We give a finite test for all such identifications between two complete zero sets.}{exponential polynomials, algebraic independence, Schanuel inequality, Newton polytopes\par
\smallskip\noindent\emph{2020 Mathematics Subject Classification.}\enspace 11J81, 11J85, 30C15}

\section{Width and the frequency differences}
Consider a root of $x+3=\ee^x+\ee^{\sqrt2 x}$. Can one generate it by solving a succession of equations $P(w,\ee^w)=0$ in one variable, each with coefficients obtained earlier? For comparison, $x\ee^x=\ee^{\sqrt2 x}$ reduces to one such equation by division and rescaling. Both equations have two exponential terms. The relevant invariant is determined by the differences among the frequencies, counting zero when a term without an exponential occurs.

Let $k=\K\subset\C$. A finite set $A\subset k$ of at least two elements and nonzero $p_a\in k[X]$ give
\begin{equation}\label{eq:f}
  f(z)=\sum_{a\in A}p_a(z)\ee^{az},\qquad
  \Gamma_f=\sum_{a,a'\in A}\Z(a-a'),\qquad
  d_f=\dim_{\Q}\Span\Gamma_f .
\end{equation}
Choose $a_0\in A$. In the group ring $k[X][\Gamma_f]$, with $Y^aY^b=Y^{a+b}$, put
\begin{equation}\label{eq:F}
  F(X,Y)=\sum_{a\in A}p_a(X)Y^{a-a_0},\qquad m_f=\deg_X F .
\end{equation}
An integral basis of $\Gamma_f$ makes this a Laurent polynomial ring in $d_f$ variables over $k[X]$. We assume that $F$ is irreducible in this ring and $m_f>0$. Changing $a_0$ multiplies $F$ by a unit. All roots considered below are nonzero complex roots of equations satisfying these hypotheses.

For a set $B$ of supplied roots, start with the algebraic closure of $k(B)$ inside $\C$. Ordinary steps allow exponentiation, every logarithm of a nonzero number and algebraic adjunction. A step of width $s\ge1$ selects one isolated common zero $w\in\C^s$ of finitely many equations
\[
   P_j(w,\ee^w)=0,\qquad P_j\in K[X_1,\ldots,X_s,Y_1,\ldots,Y_s],
\]
where $K$ is the field already available. Adjoin $w,\ee^w$ coordinatewise and take algebraic closure inside $\C$. All auxiliary variables count. Let $H_b(B)$ consist of the numbers obtainable in finitely many ordinary steps and steps of width at most $b$, for an integer $b\ge0$. These fields are algebraically closed by concatenation and finite character. Thus $L=H_0(\varnothing)$ is the Liouvillian field in the sense of Chow \cite{Chow}. Width concerns generation of specified numbers, with any choice of isolated root allowed.

Our numerical hypothesis is the complex Schanuel inequality for every finite tuple $u$
\begin{equation}\tag{SC}\label{eq:sc}
  \td_k k(u,\ee^u)\ \ge\ \dim_{\Q}\Span\{u_j\}.
\end{equation}

\begin{thm}\label{th:cost}
Assume \eqref{eq:sc}. The least $b$ with $\alpha\in H_b(\varnothing)$ for a root of $f$ is $d_f$. More generally, take roots $\alpha_i$ of possibly different $f_i$ and identify two roots when their quotient belongs to $k^\times$. The number $d_i=d_{f_i}$ is constant on each class. For any $B$ and $b$, choose one representative of each class missing from $B$ with $d_i>b$. These representatives are algebraically independent over $H_b(B)$. Every root in any other class belongs to $H_b(B)$.

For a finite subset of the selected representatives the least width of one additional system obtaining them is $\sum_i d_i$, counting zero for the empty subset. Arbitrary steps of width at most $b$ and ordinary steps are allowed before and after that system. All upper bounds for a given choice of representatives hold without \eqref{eq:sc}.
\end{thm}

The final section computes all possible ratios from the equations alone. Thus for a finite list of equations one can test independence of the union of their distinct nonzero roots without approximating a single root.

\subsection{Relation to other results}
Lin's single-slope obstruction, quoted in \cite[Theorem~1]{Chow} from \cite{Lin}, and Wang's several-slope obstruction \cite[Theorem~1]{Wang} both give exclusion from $L$. For Wang's independent algebraic slopes $c_j$, expand the polynomial in the exponential variables. Its distinct monomials give distinct frequencies $\sum_j n_j c_j$. Localization at the variables preserves irreducibility since the polynomial involves $X$ and cannot divide a monomial. Removing the common frequency leaves an irreducible element in the smaller difference lattice as well, since nonunits stay nonunits in the larger Laurent ring. Theorem~\ref{th:cost} gives the precise positive width. For a single direction, Henriksson \cite[Theorem~1]{Roots} classifies relations over $L$ and Chen \cite[Theorem~1.2]{Zeros} over $k$.

Chen \cite[Paper~2, Definition~4.1 and Theorem~4.2]{Seven} computes the maximum step size needed for a weighted sum of powers at a nonzero algebraic level. His frequencies are logarithms of multiplicatively independent positive algebraic numbers. Related results of Henriksson \cite[Theorem~1]{Powers} and Chen \cite[Theorem~1.1]{Binomial} use logarithms of algebraic numbers as well. Here the frequencies themselves are algebraic and the polynomial dependence on $X$ will exclude translations and normalize a finite ratio test.

The earlier project manuscript \cite{AF} develops the general framework of finite spaces attaining equality in \eqref{eq:sc}, in particular its Corollary~10.3. Its Section~15 treats nested arguments with a Laurent equation independent of $X$. The present specialization to mixed coefficients and the degree-normalized ratio test were derived in the subsequent comparison with Wang's paper. We give direct proofs, without the general lattice theorem of \cite{AF} or a decomposition theorem for strong extensions as in \cite[\S5]{Kirby}.

\section{Finite spaces of arguments}
Assume \eqref{eq:sc} from now on unless indicated otherwise. For a finite-dimensional rational space $T\subset\C$ put $K_T=\ac(k(T,\ee^T))$, where $\ac$ means algebraic closure inside $\C$. Call $T$ balanced when $\td_k K_T=\dim_{\Q}T$. To generate $K_T$ up to algebraic closure, a basis and its exponentials suffice, by clearing denominators. We recall two facts from \cite[\S2]{AF} and \cite[Paper~2, Lemma~4.3]{Seven}.

\begin{lem}\label{lem:meet}
If $T,V$ are balanced, then so are $T+V,T\cap V$, and $K_T\cap K_V=K_{T\cap V}$. If $T\cap V=0$, every finite tuple in $K_T$ has the same transcendence degree over $K_V$ as over $k$.
\end{lem}
\begin{prf}
Since $K_{T+V}=\ac(K_T K_V)$, the dimension formula and submodularity give
\[
\begin{aligned}
 \dim T+\dim V
 &\le \td_k K_{T+V}+\td_k K_{T\cap V}\\
 &\le \td_k K_{T+V}+\td_k(K_T\cap K_V)
 \le \dim T+\dim V .
\end{aligned}
\]
Equality and algebraic closedness give the first assertions. If $T\cap V=0$, every transcendence basis of $K_T/k$ thus stays independent over $K_V$. Extend an independent subtuple to such a basis.
\end{prf}

\begin{lem}\label{lem:step}
Over $K_T$ with $T$ balanced, a width-$s$ step with solution $w$ gives the field $K_{T'}$ for $T'=T+\Span\{w_j\}$. This space is balanced and $\dim(T'/T)\le s$. The same holds with $s=1$ for an ordinary step adjoining $w,\ee^w$ when either already belongs to $K_T$.
\end{lem}
\begin{prf}
The field description follows by taking rational powers. Write $r=\dim(T'/T)$, so that \eqref{eq:sc} gives $\td_{K_T}K_{T'}\ge r$. The upper bound is immediate if $r=0$ or if one endpoint is known in an ordinary step with $r=1$. Otherwise choose $t$ lifting a basis modulo $T$ and rescale it to write
\[
 w=v+Mt,\qquad v\in T^s,\quad M\in\Z^{s\times r},\quad \operatorname{rank} M=r.
\]
Under $(X,Y)\mapsto(v+MX,\ee^vY^M)$, with row monomials, the pulled-back polynomial equations vanish on the algebraic locus of $(t,\ee^t)$ over $K_T$ in $\C^r\times(\C^\times)^r$. This point is generic over $K_T$, so it is smooth on the locus, whose dimension is $\td_{K_T}K_{T'}$. Here irreducibility survives extension to $\C$ since $K_T$ is algebraically closed. Intersect the germ with $Y=\exp X$. The intersection is isolated by the injective affine substitution and isolation of $w$. The $r$ holomorphic equations cut dimension by at most $r$ by the height theorem in the local ring of convergent power series. This proves the upper bound.
\end{prf}

\section{What one root determines}
Fix $f$ as in \eqref{eq:f}, a root $\alpha$ and a basis $b_1,\ldots,b_d$ of $\Gamma_f$, with $d=d_f$. Write $V_f=\Span\Gamma_f$ and $U_\alpha=\alpha V_f$. The following test uses only the support and irreducibility of \eqref{eq:F}.

\begin{lem}\label{lem:strict}
The space $U_\alpha$ is balanced. Neither $u$ nor $\ee^u$ lies in $k$ for $0\ne u\in U_\alpha$. For every nonzero proper subspace $D<U_\alpha$,
\begin{equation}\label{eq:strict}
 \td_k K_D=\dim D+1 .
\end{equation}
\end{lem}
\begin{prf}
Evaluate $X$ at $\alpha$ and $Y^a$ at $\ee^{a\alpha}$. The image has fraction field $k(\alpha,\ee^{b_1\alpha},\ldots,\ee^{b_d\alpha})$. Its transcendence degree is at least $d$ by \eqref{eq:sc}, since $\alpha\ne0$, and at most $d$ by $F=0$. The kernel is therefore a height-one prime of the Laurent polynomial ring, necessarily $(F)$. This is the common-zero argument of \cite[\S4]{FR} in a fixed lattice. A nonzero $u\in U_\alpha$ is an algebraic multiple of $\alpha$. Algebraicity of $u$ would give a relation in $X$ alone, and algebraicity of $\ee^u$ would give one in $Y$ alone after clearing denominators. Both are impossible. Indeed $F$ has positive $X$-degree and positive width in some Laurent direction.

More precisely, for any rational linear functional on $V_f$, the difference between its maximum and minimum on a Laurent support adds under multiplication. The two extreme parts multiply without vanishing. Take a basis of $D$ of the form $\alpha a_1,\ldots,\alpha a_r$ with $a_j\in\Gamma_f$. A nontrivial polynomial relation among $\alpha$ and the $\ee^{a_j\alpha}$ would give a nonzero multiple of $F$ supported in $\Span\{a_j\}$, because the $a_j$ are independent. A nonzero functional annihilating these $a_j$ has width zero on this multiple and positive width on $F$, a contradiction. These $r+1$ independent numbers generate $K_D$ up to algebraic closure since $r>0$.
\end{prf}

It follows that for any balanced $T$ either $U_\alpha\subseteq T$ or $U_\alpha\cap T=0$. The first alternative holds exactly when $\alpha\in K_T$, by Lemma~\ref{lem:meet} and $\alpha\notin k$. In particular $U_\alpha=U_\beta$ if $\beta/\alpha\in k^\times$, since their graph fields then share $\alpha$. Conversely any nonzero common direction implies this proportionality. This also proves that the space and its dimension are independent of the equation used for a given root.

\section{Several roots and auxiliary systems}
\begin{lem}\label{lem:sum}
Let $T$ be balanced and let $U_1,\ldots,U_n$ be distinct spaces of roots as above, none contained in $T$. Then $T+U_1+\cdots+U_n$ is a direct sum.
\end{lem}
\begin{prf}
Take a shortest counterexample. The preceding dichotomy gives $n\ge2$. Put $U=U_n$, $W=U_{n-1}$, $V=T+\sum_{j<n-1}U_j$. These three balanced spaces meet pairwise in zero by minimality and distinctness. But $U\cap(V+W)\ne0$, so $U\subseteq V+W$. Use the notation of Lemma~\ref{lem:strict} for $U$ and write
\[
 b_j\alpha=v_j+w_j,\quad v_j\in V,\quad w_j\in W,\qquad
 x=v_1/b_1,\quad y=w_1/b_1 .
\]
Then $\alpha=x+y$ and $y\notin k$, since $w_1\ne0$ and $W$ is a root space. By Lemma~\ref{lem:meet}, $(\alpha,\ee^{b_1\alpha},\ldots,\ee^{b_d\alpha})$ still has transcendence degree $d$ over $K_W$. Over that field the tuple $(x,\ee^{v_1},\ldots,\ee^{v_d})$ has kernel generated by
\[
 F(X+y,\ee^{w_1}Y_1,\ldots,\ee^{w_d}Y_d).
\]
Indeed $F$ stays irreducible on extending the algebraically closed field $k$, and the substitution is invertible. This latter tuple lies in $K_V$, so by the same lemma it has transcendence degree $d$ already over $k$. Its height-one kernel there has an irreducible generator over $k$, still irreducible over $K_W$. The two generators differ by a scalar and a Laurent monomial. Choose any coefficient $p_a(X)$ of degree $m>0$. In the translated generator the ratio of its coefficients of $X^{m-1}$ and $X^m$ is
\[
  m y+\frac{[X^{m-1}]p_a}{[X^m]p_a}.
\]
The generator over $k$ forces this ratio into $k$, contradicting $y\notin k$.
\end{prf}

\begin{prf}[Proof of Theorem~\ref{th:cost}]
Write the equation $F=0$ in the basis $b_j$ and substitute $X=w_1/b_1$, $Y_j=\ee^{w_j}$. Clear Laurent denominators and add $b_1w_j=b_jw_1$ for $j>1$. This width-$d$ system has $(b_j\alpha)_j$ as an isolated solution. In fact $f$ is not identically zero. To isolate the term of frequency $a$ apply the product of $(\mathrm d/\mathrm dz-c)^{1+\deg p_c}$ over $c\ne a$. Each factor acts invertibly on the polynomial part of the term at $a$, in its bounded degree space. Thus the analytic equation on the line has isolated zeros. Combining independent blocks gives the sum upper bound, and supplied representatives give their whole classes by scalar multiplication.

Any proposed construction or dependence uses only a finite subset of $B$. Start with $T$ the sum of its root spaces, so that $K_T$ contains those inputs. No selected space $U_i$ is contained in $T$, by Lemma~\ref{lem:sum} applied to distinct classes over zero. Follow the construction using Lemma~\ref{lem:step}. For a missing $U_i$ to enter at a step, its intersection with the available space must grow from zero to $U_i$. A step of width at most $b$ cannot do so. Neither can an ordinary step, even for $d_i=1$. Indeed a new nonzero $u\in U_i$ would be $t+qa$ with $t$ in the old space, $q\in\Q^\times$ and $a$ the new argument. One of $u,\ee^u$ would then belong to the old field, by clearing denominators. Its intersection with $K_{U_i}$ is $k$, contradicting Lemma~\ref{lem:strict}.

At any such finite stage apply Lemma~\ref{lem:sum} over the current space. Adding the selected spaces increases transcendence degree by the sum of their dimensions, by balance. Each root extends to a transcendence basis of its own graph field over $k$. The union of these bases stays independent over the current field, which excludes the proposed dependence. Finally, immediately before the additional system the selected spaces still form a direct sum modulo the available space. They must all enter at this step because later narrow or ordinary steps cannot acquire any missing one. Lemma~\ref{lem:step} gives the sum lower bound.
\end{prf}

\section{A finite test for algebraic ratios}
Let $g$ have support $B_g$ and normalized polynomial $G$, using the conventions of \eqref{eq:f}--\eqref{eq:F}. We seek the set of $t\in k^\times$ such that $f(\alpha)=g(t\alpha)=0$ for some $\alpha\ne0$. The common-factor principle is familiar from Fischler and Rivoal \cite[Theorems~1.7 and 4.1]{FR}. The question here is which substitutions to try. Compare the tests in \cite[Theorem~7]{Roots}, \cite[\S4]{Powers} and \cite[Proposition~15.4]{AF}.

\begin{thm}\label{th:test}
Under \eqref{eq:sc}, enumerate the following finite set, discarding any $t$ with $V_f\ne tV_g$
\begin{equation}\label{eq:cand}
 \left\{\frac{m_g}{m_f}\frac{a-a'}{c-c'}:
       a,a'\in A,\ a\ne a',\quad c,c'\in B_g,\ c\ne c'\right\}.
\end{equation}
For each remaining $t$ put $\Gamma=\Gamma_f+t\Gamma_g$. In $k[X][\Gamma]$ test whether $F$ and $G_t$, obtained from $G$ by $X\mapsto tX$, $Y^c\mapsto Y^{tc}$, have a nonunit common factor. Exactly the successes give the desired ratios. Each success gives infinitely many nonzero root pairs.
\end{thm}
\begin{prf}
Suppose the pair exists. Equality $U_\alpha=U_{t\alpha}$ gives $V_f=tV_g$. Both lattices have finite index in $\Gamma$. At $\alpha$ the evaluation kernel in $k[X][\Gamma]$ still has height one since adjoining the extra monomials is algebraic. It is generated by a common irreducible factor $H$.

For a nonzero polynomial $P$ write $\Delta(P)$ for the convex hull of its frequency support in $\Gamma\otimes_{\Z}\R$. This uses lattice coordinates, even for real frequencies. Under multiplication these polytopes add by Minkowski addition, since extreme parts multiply for each linear functional. For any irreducible factor $H$ of $F$ in the larger ring, form the product of its transforms under all $q=[\Gamma:\Gamma_f]$ characters of $\Gamma/\Gamma_f$, acting by $Y^a\mapsto\chi(a)Y^a$. The product and its quotient into $F^q$ are invariant and thus lie in the smaller ring. The product is a nonunit, so is a unit times $F^r$ for some $r>0$. Consequently, up to translation of the polytopes,
\[
 q\Delta(H)=r\Delta(F),\qquad q\deg_X H=r m_f .
\]
In particular $H$ has positive $X$-degree and at least two frequencies. Applying this to a common factor and to both equations yields, up to translation,
\[
  \frac{\Delta(F)}{m_f}=\frac{\Delta(H)}{\deg_X H}
                       =\frac{\Delta(G_t)}{m_g}.
\]
Taking a difference of two distinct vertices gives \eqref{eq:cand}. The equality of differences takes place in the rational span of the lattice, where we can read it as an equality of algebraic numbers.

Conversely, specialize $H$ at $X=z$, $Y^a=\ee^{az}$. This yields a nonzero entire function of order at most one with at least two distinct frequencies. It has infinitely many zeros, since otherwise Hadamard factorization would express it as a polynomial times a single exponential, contradicting the linear independence proved with differential operators above. Every nonzero zero supplies a pair, without any appeal to \eqref{eq:sc} in this direction. All computations use exact algebraic number arithmetic, integer basis changes and Laurent gcds. For the latter, clear monomial units and take polynomial gcds over a number field containing the coefficients. Coprimality persists on extending the field, by Gauss's lemma or by taking all conjugates of a putative common factor.
\end{prf}

For the union of the distinct nonzero roots of finitely many equations, test all ordered pairs including each equation with itself. By Theorem~\ref{th:cost}, independence over $L$ holds exactly when no $t\ne1$ succeeds. A success at $t=1$ merely records a shared root. Over $H_b(\varnothing)$ one must additionally have every $d_f>b$, as each equation has infinitely many roots by the same factorization argument.

\subsection{Examples, limits and verification}
For $x+3-\ee^x-\ee^{\sqrt2 x}$ the Laurent polynomial $X+3-Y_1-Y_2$ is irreducible by its monic linear dependence on $X$. There is a real root between $0$ and $1$. The frequency polytope is a triangle in lattice coordinates. Any internal ratio $t$ is real by \eqref{eq:cand}. Multiplication by $t$ permutes the nonzero vertex differences, so some positive power of $t$ is one. The value $-1$ is impossible because a triangle is not centrally symmetric. Thus each root stays transcendental even when all the others and arbitrary successive width-one systems are available. The equation $x\ee^x-\ee^{\sqrt2 x}$ has $d_f=1$ and reduces to $x=\ee^{(\sqrt2-1)x}$.

The root at zero of $X+1-\ee^X$ requires no inversion. Without $m_f>0$, the nonzero roots of $\ee^X-1$ are already logarithms. Without irreducibility, multiplying the triangle example by $X-1$ introduces a root of width zero. A larger frequency lattice can introduce factors. For example $Y-X^2$ is irreducible over $k[X]$ in one Laurent variable but splits after $Y=Z^2$. The common-lattice test allows precisely this kind of splitting. The test decides existence of proportional pairs, and does not identify an individual complex zero supplied only as a decimal approximation.

The argument is a written proof conditional on \eqref{eq:sc}. For the external statement and proof files see \cite{SC}. The checks in \cite{AF} concern specified earlier declarations. Neither theorem of this note has been formally verified here. The ratio test can be reproduced directly from \eqref{eq:cand} and the two Laurent polynomials. No numerical evidence enters the proof.

\Disclosure
\clearpage\begin{sources}
\bibitem{AF} Arithmetic and Fractals.
Independence over Liouvillian numbers and the cost of exponential systems.
Project preprint, v0.15.0, 29 December 2026.
\bibitem{Seven} J. Chen. Algebraic independence and convergence radii for exponential equations and Lambert inverses.
In \emph{Seven Papers in Number Theory and Analysis}, paper 2, version 1.1, 2026.
\DOI{10.5281/zenodo.25453093}.
\bibitem{Zeros} J. Chen. Algebraic independence of exponential zeros without primitivity.
Preprint, version 1.1, 2026. \DOI{10.5281/zenodo.25436024}.
\bibitem{Binomial} J. Chen. Binomial factors and closed-form zeros of exponential polynomials.
Preprint, version 1.2, 2026. \DOI{10.5281/zenodo.25436067}.
\bibitem{Chow} T. Y. Chow. What is a closed-form number?
\emph{American Mathematical Monthly} \textbf{106} (1999), 440--448.
\DOI{10.1080/00029890.1999.12005066}.
\bibitem{FR} S. Fischler and T. Rivoal.
Zeros of $E$-functions and of exponential polynomials defined over $\K$.
Preprint, 2025. \RefArxiv{2503.20345v1}.
\bibitem{Powers} A. Henriksson. Closed forms and algebraic relations among zeros of power sums.
Preprint, version 1, 2026. \DOI{10.5281/zenodo.25138599}.
\bibitem{Roots} A. Henriksson. Algebraic relations among roots on the exponential graph.
Preprint, version 1, 2026. \DOI{10.5281/zenodo.25138081}.
\bibitem{Kirby} J. Kirby. Finitely presented exponential fields.
\emph{Algebra \& Number Theory} \textbf{7} (2013), 943--980.
\DOI{10.2140/ant.2013.7.943}.
\bibitem{Lin} F.-C. Lin.
\href{https://www.jstor.org/stable/43836165}{Schanuel's conjecture implies Ritt's conjectures}.
\emph{Chinese Journal of Mathematics} \textbf{11} (1983), 41--50. As cited by Chow.
\bibitem{SC} OpenAI.
\href{https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean}{Schanuel's conjecture}.
Preprint and Lean source, December 2026.
\bibitem{Wang} M. Wang.
\href{https://aixiv.online/html/2612.13819v1}{Elementary numbers, exponential equations and Lambert $W$ under Schanuel's conjecture}.
aiXiv:2612.13819v1, submitted 31 December 2026.
\end{sources}
\end{document}
