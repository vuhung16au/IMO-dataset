\begin{asy}
size(15cm);

pair A = dir(117);
pair C = dir(150);
pair D = dir(30);
filldraw(unitcircle, opacity(0.1)+lightcyan, blue);
pair B = reflect(C, D)*A;
pair M = circumcenter(A, B, C);
pair N = circumcenter(A, B, D);
pair P = origin;
draw(circumcircle(A, C, B), gray);
draw(circumcircle(A, D, B), gray);
draw(C--D, blue);
draw(A--B, blue);
pair H = orthocenter(P, M, N);
pair A_prime = C+D-A;
pair T = M+N-A;
pair E = extension(A, P, M, T);
pair F = extension(A, P, N, T);
draw(A--F, lightred);
draw(C--A_prime, lightred);
draw(F--D, lightred);
draw(M--H--N, lightred);
draw(circumcircle(A_prime, E, F), gray);

draw(A_prime--B, blue);
draw(circumcircle(B, E, F), purple);
draw(M--T, dashed);
draw(N--F, dashed);
draw(C--A--D, lightred);
markangle("$\alpha$", n=1, radius=18.0, D,C,A, deepgreen);
markangle("$\beta$", n=2, radius=30.0, A,D,C, deepgreen);
markangle("$\alpha$", n=1, radius=18.0, C,D,F, deepgreen);
markangle("$\beta$", n=2, radius=30.0, E,C,D, deepgreen);
markangle("$90^{\circ}-\alpha$", n=3, radius=14.0, C,A,B, deepcyan);
markangle("$90^{\circ}-\alpha$", n=3, radius=14.0, E,A,D, deepcyan);

dot("$A$", A, dir(A));
dot("$C$", C, dir(C));
dot("$D$", D, dir(D));
dot("$B$", B, dir(225));
dot("$M$", M, dir(125));
dot("$N$", N, dir(N));
dot("$P$", P, dir(250));
dot("$H$", H, dir(270));
dot("$A'$", A_prime, dir(315));
dot("$T$", T, dir(230));
dot("$E$", E, dir(260));
dot("$F$", F, dir(315));

/* --------------------------------+
| TSQX: by CJ Quines and Evan Chen |
| https://github.com/vEnhance/tsqx |
+----------------------------------+
!size(15cm);

A = dir 117
C = dir 150
D = dir 30
unitcircle / 0.1 lightcyan / blue
B 225 = -A+2*foot A C D
M 125 = circumcenter A B C
N = circumcenter A B D
P 250 = origin
circumcircle A C B / gray
circumcircle A D B / gray
C--D / blue
A--B / blue
H 270 = orthocenter P M N
A' 315 = C+D-A
T 230 = M+N-A
E 260 = extension A P M T
F 315 = extension A P N T
A--F / lightred
C--A' / lightred
F--D / lightred
M--H--N / lightred
circumcircle A' E F / gray

A'--B / blue
circumcircle B E F / purple
M--T / dashed
N--F / dashed
C--A--D / lightred
!markangle("$\alpha$", n=1, radius=18.0, D,C,A, deepgreen);
!markangle("$\beta$", n=2, radius=30.0, A,D,C, deepgreen);
!markangle("$\alpha$", n=1, radius=18.0, C,D,F, deepgreen);
!markangle("$\beta$", n=2, radius=30.0, E,C,D, deepgreen);
!markangle("$90^{\circ}-\alpha$", n=3, radius=14.0, C,A,B, deepcyan);
!markangle("$90^{\circ}-\alpha$", n=3, radius=14.0, E,A,D, deepcyan);
*/
\end{asy}
