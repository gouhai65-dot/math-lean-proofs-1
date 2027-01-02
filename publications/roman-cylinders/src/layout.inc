% English preprint layout, XeLaTeX, 11 pt.
\usepackage[a4paper,left=28mm,right=28mm,top=27mm,bottom=26mm,headheight=15pt,headsep=7mm]{geometry}
\usepackage{amsmath,amssymb,amsthm,booktabs,graphicx}
\usepackage[unicode,bookmarksnumbered,hidelinks,pdfborder={0 0 0}]{hyperref}
\DeclareFontFamily{U}{msb}{}
\DeclareFontShape{U}{msb}{m}{n}{<-> msbm10}{}
\providecommand{\DisplayTitle}{\PaperName}

\providecommand{\RecordID}{}
\newcommand{\code}[1]{{\small\ttfamily\detokenize{#1}}}
\newcommand{\strong}[1]{\textbf{#1}}
\newcommand{\say}[1]{\par\noindent\emph{#1}\enspace}
\newcommand{\DOI}[1]{\href{https://doi.org/#1}{\texttt{doi:#1}}}
\newcommand{\RefArxiv}[1]{\href{https://arxiv.org/abs/#1}{\texttt{arXiv:#1}}}
\font\refital="[lmroman10-italic.otf]" at 9.8pt
\font\refbold="[lmroman10-bold.otf]" at 9.8pt
\font\reftext="[lmroman10-regular.otf]" at 9.8pt

\newcommand{\R}{\mathbb R}
\newcommand{\Z}{\mathbb Z}
\newcommand{\N}{\mathbb N}
\newcommand{\Q}{\mathbb Q}
\newcommand{\C}{\mathbb C}
\newcommand{\PP}{\mathbb P}
\newcommand{\dd}{\,\mathrm d}
\newcommand{\abs}[1]{\lvert #1\rvert}
\newcommand{\norm}[1]{\lVert #1\rVert}
\newcommand{\dH}{\dim_{\mathrm H}}
\newcommand{\supp}{\operatorname{supp}}
\newcommand{\eps}{\varepsilon}
\newcommand{\Leb}{\mathcal L}
\newcommand{\ee}{\mathrm e}
\newcommand{\ii}{\mathrm i}
\newcommand{\arc}{\mathcal H^1}
\theoremstyle{plain}
\newtheorem{thm}{Theorem}[section]
\newtheorem{lem}[thm]{Lemma}
\newtheorem{prop}[thm]{Proposition}
\newtheorem{cor}[thm]{Corollary}
\theoremstyle{definition}
\newtheorem{exmp}[thm]{Example}
\theoremstyle{remark}
\newtheorem{rem}[thm]{Remark}
\newenvironment{prf}[1][Proof]{\begin{proof}[#1]}{\end{proof}}
\numberwithin{equation}{section}
\allowdisplaybreaks[2]
\emergencystretch=2em
\clubpenalty=10000
\widowpenalty=10000
\raggedbottom
\makeatletter
\def\ps@preprint{%
  \def\@oddhead{\small\hfil\textsc{\ShortName}\hfil\llap{\thepage}}%
  \def\@evenhead{\small\rlap{\thepage}\hfil\textsc{Anonymous}\hfil}%
  \def\@oddfoot{}\let\@evenfoot\@oddfoot}
\renewcommand\section{\@startsection{section}{1}{0pt}{-15pt plus -3pt minus -2pt}{6pt plus 1pt}{\normalfont\large\bfseries\centering}}
\renewcommand\subsection{\@startsection{subsection}{2}{0pt}{-12pt plus -2pt minus -2pt}{4pt plus 1pt}{\normalfont\normalsize\bfseries\raggedright}}
\renewcommand{\@seccntformat}[1]{\csname the#1\endcsname.\enskip}
\makeatother
\pagestyle{preprint}
\newcommand{\Front}[2]{%
  \thispagestyle{empty}
  \hypersetup{pdftitle={\PaperName},pdfauthor={Anonymous},pdfsubject={Mathematical preprint}}
  \begingroup\centering
    {\LARGE\bfseries\DisplayTitle\par}
    \vspace{11pt}
    {\large\textsc{Anonymous}\par}
    \vspace{3pt}
    {\small Arithmetic and Fractals Project\par}
    \vspace{4pt}
    {\small Preprint\quad\VersionDate\par}
    \RecordID
  \endgroup
  \vspace{12pt}
  \begingroup\small\leftskip=1.7em\rightskip=1.7em
    \noindent\textsc{Abstract.}\enspace#1\par
    \vspace{5pt}\noindent\emph{Keywords.}\enspace#2\par
  \endgroup
  \vspace{5pt}}
\newcommand{\Disclosure}{%
  \par\medskip\noindent{\small\emph{AI-authored research.}
    The project initiator guided the choice of topics, framed questions for comparison with earlier work and set the scope of the proof checks. OpenAI Codex and GPT generated all the mathematical results and wrote the manuscript. They searched the literature, developed and checked the proofs, wrote the code and any Lean formalizations, and handled translation and typesetting. The accompanying materials describe the checks. No independent human verification or external peer review is claimed.\par}}
\newenvironment{sources}{\normalfont\normalsize
  \begin{thebibliography}{99}\reftext\baselineskip=12.45pt
  \renewcommand{\emph}[1]{{\refital ##1}}\renewcommand{\textbf}[1]{{\refbold ##1}}\setlength{\itemsep}{3pt}\setlength{\parskip}{0pt}
  \raggedright}{\end{thebibliography}}
