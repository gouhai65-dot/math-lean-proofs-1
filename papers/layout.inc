% Shared XeLaTeX layout. The build script stages this file beside each entry.
\usepackage[a4paper,left=28mm,right=28mm,top=27mm,bottom=26mm,headheight=15pt,headsep=7mm,footskip=12mm]{geometry}
\usepackage{amsmath,amssymb,amsthm,booktabs,graphicx,color}
\definecolor{navy}{rgb}{0.065,0.164,0.245}
\definecolor{greenblue}{rgb}{0.0,0.335,0.334}
\definecolor{quiet}{rgb}{0.29,0.35,0.40}
\definecolor{hair}{rgb}{0.71,0.78,0.80}
\usepackage[unicode,bookmarksnumbered,colorlinks=true,linkcolor=greenblue,citecolor=greenblue,urlcolor=greenblue]{hyperref}
\ifzh
  \long\def\Bi#1#2{#2}
  \def\heavyfile{[NotoSerifCJKsc-Bold.otf]}
  \font\zhbody="[NotoSerifCJKsc-Regular.otf]" at 10.35pt
  \font\zhabstract="[NotoSerifCJKsc-Regular.otf]" at 9.75pt
  \def\Body{\zhbody\baselineskip=16.4pt}
  \def\Aside{\zhabstract\baselineskip=15.2pt}
  \XeTeXlinebreaklocale "zh"
  \XeTeXlinebreakskip=0pt plus 1pt
  \parindent=2em
\else
  \long\def\Bi#1#2{#1}
  \def\heavyfile{[lmroman10-bold.otf]}
  \def\Body{\normalfont\normalsize\baselineskip=14.55pt}
  \def\Aside{\normalfont\small\baselineskip=13.35pt}
  \parindent=1.35em
\fi
\font\headline="\heavyfile" at \Bi{20pt}{19pt}
\font\partfont="\heavyfile" at \Bi{14.3pt}{14.1pt}
\font\subfont="\heavyfile" at \Bi{11.4pt}{11.5pt}
\font\strongfont="\heavyfile" at \Bi{10.9pt}{10.35pt}
\font\smallbold="\heavyfile" at \Bi{9.3pt}{9.25pt}
\font\running="\heavyfile" at \Bi{8.7pt}{8.45pt}
\font\monofont="[lmmono10-regular.otf]" at 9.8pt
\newcommand{\code}[1]{{\monofont\detokenize{#1}}}
\newcommand{\strong}[1]{{\strongfont #1}}
\newcommand{\say}[2]{\par\noindent{\strongfont\color{navy}\Bi{#1}{#2}}\enspace}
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
\font\refital="[lmroman10-italic.otf]" at 9.8pt
\font\refbold="[lmroman10-bold.otf]" at 9.8pt
\font\reftext="[lmroman10-regular.otf]" at 9.8pt
\newcommand{\DOI}[1]{\href{https://doi.org/#1}{{\monofont doi:#1}}}
\newcommand{\RefArxiv}[1]{\href{https://arxiv.org/abs/#1}{{\monofont arXiv:#1}}}

\makeatletter
\def\ps@quietpage{%
  \def\@oddhead{\hbox to \textwidth{{\running\color{quiet}\ShortName}\hfil{\running\color{greenblue}\thepage}}}%
  \let\@evenhead\@oddhead
  \def\@oddfoot{}\let\@evenfoot\@oddfoot}
\renewcommand\section{\@startsection{section}{1}{0pt}{-17pt plus -3pt minus -2pt}{7pt plus 1pt}{\color{navy}\partfont\baselineskip=18.3pt\raggedright}}
\renewcommand\subsection{\@startsection{subsection}{2}{0pt}{-12pt plus -2pt minus -2pt}{4pt plus 1pt}{\color{greenblue}\subfont\baselineskip=15pt\raggedright}}
\renewcommand{\@seccntformat}[1]{\csname the#1\endcsname.\enskip}
\makeatother
\pagestyle{quietpage}
\newtheoremstyle{result}{7pt plus 2pt}{7pt plus 2pt}{\Body}{}{\strongfont\color{navy}}{.}{0.5em}{}
\theoremstyle{result}
\newtheorem{thm}{\Bi{Theorem}{定理}}[section]
\newtheorem{lem}[thm]{\Bi{Lemma}{引理}}
\newtheorem{prop}[thm]{\Bi{Proposition}{命题}}
\newtheorem{cor}[thm]{\Bi{Corollary}{推论}}
\newtheorem{exmp}[thm]{\Bi{Example}{例}}
\newtheorem{rem}[thm]{\Bi{Remark}{注}}
\newenvironment{prf}[1][\Bi{Proof}{证明}]{\par\pushQED{\qed}\Body\noindent{\strongfont\color{greenblue}#1\Bi{.}{。}}\enspace\ignorespaces}{\popQED\par}
\numberwithin{equation}{section}
\allowdisplaybreaks[2]
\setlength{\parskip}{1.8pt plus 0.5pt minus 0.5pt}
\emergencystretch=2em
\clubpenalty=10000
\widowpenalty=10000
\raggedbottom

\providecommand{\DisplayTitle}{\PaperName}
\providecommand{\FieldName}{\Bi{MATHEMATICS}{数学}}
\newcommand{\Front}[2]{%
  \thispagestyle{empty}\Body
  \hypersetup{pdftitle={\PaperName},pdfauthor={Arithmetic and Fractals},pdfsubject={\Bi{Mathematical preprint}{数学预印稿}}}
  \noindent{\smallbold\color{greenblue}\FieldName\hfill
    \Bi{Preprint}{预印稿}\quad\VersionDate\par}
  \vspace{6pt}{\color{hair}\hrule height .6pt}\vspace{15pt}
  {\raggedright\headline\color{navy}\baselineskip=25pt\noindent\DisplayTitle\par}
  \vspace{6pt}
  \noindent{\Aside\color{quiet}\Bi{Arithmetic and Fractals}{数论与分形研究项目}\par}
  \vspace{11pt}
  \begingroup\leftskip=1.3em\rightskip=1.3em
    \Aside\noindent{\smallbold\color{greenblue}\Bi{Abstract.}{摘要}}\enspace#1\par
    \vspace{4pt}\noindent{\smallbold\color{greenblue}\Bi{Keywords.}{关键词}}\enspace#2\par
  \endgroup
  \vspace{10pt}{\color{hair}\hrule height .45pt}\vspace{2pt}
  \Body}
\newcommand{\Disclosure}{%
  \par\medskip\noindent{\Aside\color{quiet}%
    \Bi{This is a preprint under a project name. AI systems assisted with mathematical development, literature checks, drafting, translation and verification. No external peer review is claimed.}%
       {本文以项目名义发布，属研究预印稿。人工智能参与了数学推导、文献核对、写作、翻译和验证。本文尚未经过外部同行评审。}\par}}
\newenvironment{sources}{\renewcommand{\refname}{\Bi{References}{参考文献}}\normalfont\normalsize
  \begin{thebibliography}{99}\reftext\baselineskip=12.45pt
  \renewcommand{\emph}[1]{{\refital ##1}}\renewcommand{\textbf}[1]{{\refbold ##1}}\setlength{\itemsep}{3pt}\setlength{\parskip}{0pt}
  \raggedright}{\end{thebibliography}}
