\begin{asy}
pair A = dir(110);
pair B = dir(210);
pair C = dir(330);
pair M = projection(A, C)*B;
pair N = projection(A, B)*C;
draw(B--M);
draw(C--N);
filldraw(A--B--C--cycle, opacity(0.1)+lightcyan, lightblue);
draw(B--M, lightblue);
draw(C--N, lightblue);
pair W = 0.55*C+0.45*B;
pair H = A+B+C;
pair P = projection(A, W)*H;
pair X = extension(P, H, B, B+A-H);
pair Y = extension(P, H, C, C+A-H);
filldraw(circumcircle(B, N, W), opacity(0.1)+lightgreen, heavygreen);
filldraw(circumcircle(C, M, W), opacity(0.1)+lightgreen, heavygreen);
draw(X--W--Y, heavygreen);
draw(B--X, lightblue);
draw(C--Y, lightblue);

draw(X--Y, red+dotted);
draw(A--W, red+dotted);
draw(circumcircle(A, M, N), red+dashed);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$M$", M, dir(M));
dot("$N$", N, dir(N));
dot("$W$", W, dir(W));
dot("$H$", H, dir(H));
dot("$P$", P, dir(P));
dot("$X$", X, dir(X));
dot("$Y$", Y, dir(Y));

/* TSQ Source:

A = dir 110
B = dir 210
C = dir 330
M = foot B A C
N = foot C A B
B--M
C--N
A--B--C--cycle 0.1 lightcyan / lightblue
B--M lightblue
C--N lightblue
W = 0.55*C+0.45*B
H = A+B+C
P = foot H A W
X = extension P H B B+A-H
Y = extension P H C C+A-H
circumcircle B N W 0.1 lightgreen / heavygreen
circumcircle C M W 0.1 lightgreen / heavygreen
X--W--Y heavygreen
B--X lightblue
C--Y lightblue

X--Y red dotted
A--W red dotted
circumcircle A M N red dashed

*/
\end{asy}
