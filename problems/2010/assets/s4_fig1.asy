\begin{asy}
pair N = dir(100);
pair M = -N;
pair L = dir(150);
pair K = N*N/L;
pair C = dir(122);
pair D = conj(C);
pair P = extension(D, N, M, C);
pair A = -K+2*(projection(K, P)*origin);
pair B = -L+2*(projection(L, P)*origin);
pair S = circumcenter(C, P, D);
filldraw(unitcircle, opacity(0.1)+lightgreen, heavygreen);
draw(C--S--D, heavygreen);
draw(A--C--B--S, lightblue);
draw(A--D--B, lightblue);
filldraw(L--N--K--M--cycle, opacity(0.1)+lightred, lightred);
draw(M--N, lightred);
draw(K--L, lightred);
draw(A--K, dashed+orange);
draw(B--L, dashed+orange);
draw(C--M, dashed+orange);
draw(D--N, dashed+orange);
draw(S--P, heavygreen);
draw(arc(S,abs(S-D),-60,60), heavygreen);

dot("$N$", N, dir(N));
dot("$M$", M, dir(M));
dot("$L$", L, dir(170));
dot("$K$", K, dir(K));
dot("$C$", C, dir(80));
dot("$D$", D, dir(280));
dot("$P$", P, dir(P));
dot("$A$", A, dir(220));
dot("$B$", B, dir(B));
dot("$S$", S, dir(S));

/* TSQ Source:

N = dir 100
M = -N
L = dir 150 R170
K = N*N/L
C = dir 122 R80
D = conj(C) R280
P = extension D N M C
A = -K+2*foot origin K P R220
B = -L+2*foot origin L P
S = circumcenter C P D
unitcircle 0.1 lightgreen / heavygreen
C--S--D heavygreen
A--C--B--S lightblue
A--D--B lightblue
L--N--K--M--cycle 0.1 lightred / lightred
M--N lightred
K--L lightred
A--K dashed orange
B--L dashed orange
C--M dashed orange
D--N dashed orange
S--P heavygreen
!draw(arc(S,abs(S-D),-60,60), heavygreen);

*/
\end{asy}
