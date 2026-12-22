\begin{asy}
size(13cm);

pair B = dir(200);
pair C = dir(340);
pair Y = dir(130);
pair X = dir(95);
pair A = extension(B, Y, X, C);
pair M = midpoint(A--B);
pair N = midpoint(A--C);
pair K = plain.intersectionpoints(B--X, circumcircle(C, M, Y))[0];
pair L = plain.intersectionpoints(C--Y, circumcircle(B, N, X))[0];
filldraw(A--B--C--cycle, opacity(0.1)+yellow, blue);
filldraw(circumcircle(B, X, C), opacity(0.1)+red, red);
filldraw(circumcircle(M, Y, C), opacity(0.1)+blue, blue);
filldraw(circumcircle(N, X, B), opacity(0.1)+blue, blue);
filldraw(circumcircle(A, K, L), opacity(0.1)+green, deepgreen+dashed);
pair K_prime = -K+2*(projection(K, B)*circumcenter(C, M, Y));
pair L_prime = -L+2*(projection(L, C)*circumcenter(B, N, X));
draw(B--K_prime);
draw(C--L_prime);
pair E = midpoint(B--Y);
pair F = midpoint(C--X);
pair C_prime = midpoint(A--X);
pair B_prime = midpoint(A--Y);

dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$Y$", Y, dir(Y));
dot("$X$", X, dir(X));
dot("$A$", A, dir(A));
dot("$M$", M, dir(M));
dot("$N$", N, dir(N));
dot("$K$", K, dir(K));
dot("$L$", L, dir(L));
dot("$K'$", K_prime, dir(K_prime));
dot("$L'$", L_prime, dir(L_prime));
dot("$E$", E, dir(E));
dot("$F$", F, dir(F));
dot("$C'$", C_prime, dir(C_prime));
dot("$B'$", B_prime, dir(B_prime));

/* --------------------------------+
| TSQX: by Evan Chen and CJ Quines |
| https://github.com/vEnhance/tsqx |
+----------------------------------+
!size(13cm);

B = dir 200
C = dir 340
Y = dir 130
X = dir 95
A = extension B Y X C
M = midpoint A--B
N = midpoint A--C
K = IP B--X (circumcircle C M Y)
L = IP C--Y (circumcircle B N X)
A--B--C--cycle / 0.1 yellow / blue
circumcircle B X C / 0.1 red / red
circumcircle M Y C / 0.1 blue / blue
circumcircle N X B / 0.1 blue / blue
circumcircle A K L / 0.1 green / deepgreen dashed
K' = second (circumcenter C M Y) K B
L' = second (circumcenter B N X) L C
B--K'
C--L'
E = midpoint B--Y
F = midpoint C--X
C' = midpoint A--X
B' = midpoint A--Y
*/
\end{asy}
