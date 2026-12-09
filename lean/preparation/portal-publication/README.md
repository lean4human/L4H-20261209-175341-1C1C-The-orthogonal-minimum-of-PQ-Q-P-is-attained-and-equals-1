# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The orthogonal minimum of ρ(|PQ||Qᵀ P⁻¹|) is attained and equals 1

## Original statement

    Let $K\ge1$ and let $P\in GL_K(\mathbb R)$. Write $|A|$ for the entrywise absolute value, $\rho(A)$ for the maximum modulus of the complex eigenvalues of a real matrix $A$, and $M_P(Q)=|PQ|\,|Q^\top P^{-1}|$. Then $\rho(M_P(Q))\ge1$ for every $Q\in O(K)$. Moreover, if $q_1,\dots,q_K$ is the ordered Gram–Schmidt orthonormalization of the rows $p_1,\dots,p_K$ of $P$ (as vectors in $\mathbb R^K$) and $Q_*=[q_1\ \cdots\ q_K]$, then $Q_*\in O(K)$ and $\rho(M_P(Q_*))=1$. There is also some $Q\in SO(K)$ with $\rho(M_P(Q))=1$. Hence $\min_{Q\in O(K)}\rho(M_P(Q))=\inf_{Q\in O(K)}\rho(M_P(Q))=1$, and the minimum is also attained over $SO(K)$.

## Source or original work

    Mathesis: user3-2026-orthogonal-absolute-product-minimum, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23885983-resolving-user3-s-orthogonal-absolute-product-question-minimum-and/blob/b038a3cac70c59be8a9f4584eadcb062788aab35/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 2719..3019 sha256 b30f54cc1067cf6f9aef1ef4ea4a7a3f3bfeb8a838235fabe4301025fa7a81d9; quote_2: bytes 1805..1851 sha256 c953d44fc699fc6448a1cb7fe485a5a8b2e553a5ca7a5b6c66dbd227ef747833
    Mathesis target: mathesis-papers/10.5281-zenodo.23885983-resolving-user3-s-orthogonal-absolute-product-question-minimum-and/direct-dd77b75269562c9a045fea30
    Source SHA-256: 0eb9cfe6c9bf7a99f5ad166f57c98dffe3105bf92479d2d23e4a501e3ff13904
    Target SHA-256: a51d15c338f13bd562154ddc03bd1d28cd223b3caeb5de35ec1425e714619565
    Public package SHA-256: 9877f74ac2f2db2b418a065ea5d607960c95cdaebded8e47acab87903dd8f119

## Definitions and assumptions

    definitions: $O(K)=\{Q\in\mathbb R^{K\times K}:Q^\top Q=QQ^\top=I\}$, $SO(K)$ its determinant-one subgroup. $|A|$ is the entrywise absolute value. $\rho(A)$ is the maximum modulus of the complex eigenvalues of the real matrix $A$. For $P\in GL_K(\mathbb R)$, $M_P(Q)=|PQ|\,|Q^\top P^{-1}|$. The Gram-Schmidt matrix $Q_*=[q_1\ \cdots\ q_K]$, where $q_1,\dots,q_K$ is the ordered Gram-Schmidt orthonormalization of the rows $p_1,\dots,p_K$ of $P$ (as vectors of $\mathbb R^K$).
    
    domains: $K\in\mathbb N$, $K\ge1$; $P$ a real $K\times K$ matrix; $Q$ ranges over $O(K)$ (resp. $SO(K)$).
    
    quantifiers: For all $K\ge1$, for all invertible $P$: (i) for all $Q\in O(K)$, $\rho(M_P(Q))\ge1$; (ii) $Q_*\in O(K)$ and $\rho(M_P(Q_*))=1$; (iii) there exists $Q\in SO(K)$ with $\rho(M_P(Q))=1$. Together these give min = inf = 1 over $O(K)$ and attained minimum 1 over $SO(K)$.
    
    assumptions: $K\ge1$ and $P$ nonsingular ($\det P\neq0$).
    
    boundaries: $K=0$ is excluded by the source ($K\ge1$). $K=1$ is included (then $M_P(Q)=1$ for $Q=\pm1$; the SO(1) case uses $Q=1$). Equality $\rho=1$ is attained, not merely approached.
    
    nonvacuity: Any invertible $P$, e.g. the source's rational example $P=\frac15\begin{pmatrix}3&4\\-1&7\end{pmatrix}$ with $Q_*=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix}$, $M_P(Q_*)=\begin{pmatrix}1&0\\2&1\end{pmatrix}$ and $\rho(M_P(I))=1+4\sqrt{21}/25>1$.
    
    prerequisites: Triangle inequality giving $M_P(Q)\ge I$ entrywise; trace bound $K\le\operatorname{tr}M\le K\rho(M)$; Gram-Schmidt / QR of $P^\top$; spectrum of triangular matrices; invariance under diagonal sign matrices for the SO(K) refinement.
