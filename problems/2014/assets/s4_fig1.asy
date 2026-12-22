\begin{asy}
pair A = dir(70);
pair B = dir(190);
pair C = dir(350);
filldraw(unitcircle, opacity(0.1)+palecyan, lightblue);
filldraw(A--B--C--cycle, opacity(0.1)+heavycyan, blue);

pair T = 2*B*C/(B+C);
pair P = extension(A, B+A-T, B, C);
pair Q = extension(A, C+A-T, B, C);
pair M = 2*P-A;
pair N = 2*Q-A;
pair X = extension(B, M, C, N);
draw(B--M, lightblue);
draw(C--N, lightblue);

draw(A--M, lightred);
draw(A--N, orange);
real r = 0.4;
draw((B+r*dir(B-T))--(B+r*dir(T-B)), lightred);
draw((C+r*dir(C-T))--(C+r*dir(T-C)), orange);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$P$", P, dir(225));
dot("$Q$", Q, dir(225));
dot("$M$", M, dir(M));
dot("$N$", N, dir(N));
dot("$X$", X, dir(280));

/* TSQ Source:

A = dir 70
B = dir 190
C = dir 350
unitcircle 0.1 palecyan / lightblue
A--B--C--cycle 0.1 heavycyan / blue

T := 2*B*C/(B+C)
P = extension A B+A-T B C R225
Q = extension A C+A-T B C R225
M = 2*P-A
N = 2*Q-A
X = extension B M C N R280
B--M lightblue
C--N lightblue

A--M lightred
A--N orange
! real r = 0.4;
(B+r*dir(B-T))--(B+r*dir(T-B)) lightred
(C+r*dir(C-T))--(C+r*dir(T-C)) orange

*/
\end{asy}
