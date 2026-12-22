\begin{asy}
pair C = dir(200);
pair D = dir(340);
pair E = dir(240);
pair K = E*E/C;
pair B = C*K/D;
pair A = B+D-C;
pair M = projection(C, D)*E;
pair N = projection(C, B)*E;
pair P = projection(B, D)*E;
filldraw(unitcircle, opacity(0.1)+lightcyan, blue);
draw(B--C--D--cycle, blue);
filldraw(circle(E, abs(C-E)), opacity(0.1)+lightred, red+dotted);
pair F = 2*M-C;
pair G = 2*N-C;
draw(E--P, orange);
draw(E--M, orange);
draw(E--N, orange);
draw(C--G, blue);

draw(N--P, deepgreen);
draw(A--G, deepgreen);
draw(B--A--D, lightblue+dashed);
draw(A--C, lightblue+dashed);

dot("$C$", C, dir(180));
dot("$D$", D, dir(D));
dot("$E$", E, dir(E));
dot("$B$", B, dir(B));
dot("$A$", A, dir(A));
dot("$M$", M, dir(135));
dot("$N$", N, dir(N));
dot("$P$", P, dir(P));
dot("$F$", F, dir(F));
dot("$G$", G, dir(G));

/* TSQ Source:

C = dir 200 R180
D = dir 340
E = dir 240
K := E*E/C
B = C*K/D
A = B+D-C
M = foot E C D R135
N = foot E C B
P = foot E B D
unitcircle 0.1 lightcyan / blue
B--C--D--cycle blue
CP E C 0.1 lightred / red dotted
F = 2*M-C
G = 2*N-C
E--P orange
E--M orange
E--N orange
C--G blue

N--P deepgreen
A--G deepgreen
B--A--D lightblue dashed
A--C lightblue dashed

*/
\end{asy}
