\begin{asy}
size(10cm);
pair A = dir(80);
pair B = dir(220);
pair C = dir(-40);

filldraw(unitcircle, opacity(0.1)+yellow, orange);
pair O = circumcenter(A, B, C);
pair H = orthocenter(A, B, C);
pair Q = plain.intersectionpoints(circle(midpoint(A--H), abs(H-midpoint(A--H))), unitcircle)[0];
pair N = midpoint(H--Q);
pair T = midpoint(A--H);
pair N_9 = midpoint(O--H);
pair M = midpoint(B--C);
pair F = projection(B, C)*A;

filldraw(circumcircle(M, F, N), opacity(0.1)+yellow, heavyred);

pair L = M+T-N;
pair K = projection(L, H)*Q;

draw(A--B--C--cycle, red+1);
draw(A--F, red+1);
draw(T--M--L--N, red);
draw(M--Q--A, brown);
draw(Q--K--L, brown);

filldraw(A--Q--L--cycle, opacity(0.1)+cyan, cyan);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$O$", O, dir(O));
dot("$H$", H, dir(H));
dot("$Q$", Q, dir(Q));
dot("$N$", N, dir(N));
dot("$T$", T, dir(T));
dot("$N_9$", N_9, dir(N_9));
dot("$M$", M, dir(M));
dot("$F$", F, dir(F));
dot("$L$", L, dir(L));
dot("$K$", K, dir(K));

/* TSQ Source:

!size(10cm);
A = dir 80
B = dir 220
C = dir -40

unitcircle 0.1 yellow / orange
O = circumcenter A B C
H = orthocenter A B C
Q = IP CP midpoint A--H H unitcircle
N = midpoint H--Q
T = midpoint A--H
N_9 = midpoint O--H
M = midpoint B--C
F = foot A B C

circle M F N 0.1 yellow / heavyred

L = M+T-N
K = foot Q L H

A--B--C--cycle red+1
A--F red+1
T--M--L--N red
M--Q--A brown
Q--K--L brown

A--Q--L--cycle 0.1 cyan / cyan

*/
\end{asy}
