\begin{asy}
pair C = dir(110);
pair A = dir(210);
pair B = dir(330);

pair A_1 = 0.45*C+0.55*B;
pair P = 0.53*A+0.47*A_1;
pair B_1 = midpoint(A--C);
pair Q = extension(B, B_1, P, P+A-B);
pair T = extension(A_1, Q, B_1, P);
pair X = extension(A, B, P, T);
pair Y = extension(A, B, Q, T);

filldraw(A--B--C--cycle, opacity(0.1)+lightcyan, lightblue);
filldraw(circumcircle(A, C, X), opacity(0.05)+yellow, lightred);
filldraw(circumcircle(B, C, Y), opacity(0.05)+yellow, lightred);
draw(A--A_1, lightblue);
draw(B--B_1, lightblue);
draw(P--Q, blue);
draw(C--T, deepgreen);
pair P_1 = -X+2*(projection(X, P)*circumcenter(A, X, C));
pair Q_1 = -Y+2*(projection(Y, Q)*circumcenter(B, Y, C));
draw(P_1--T--Q_1, orange);

dot("$C$", C, dir(C));
dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$A_1$", A_1, dir(A_1));
dot("$P$", P, dir(160));
dot("$B_1$", B_1, dir(B_1));
dot("$Q$", Q, dir(20));
dot("$T$", T, dir(T));
dot("$X$", X, dir(X));
dot("$Y$", Y, dir(Y));
dot("$P_1$", P_1, dir(P_1));
dot("$Q_1$", Q_1, dir(Q_1));

/* --------------------------------+
| TSQX: by Evan Chen and CJ Quines |
| https://github.com/vEnhance/tsqx |
+----------------------------------+
C = dir 110
A = dir 210
B = dir 330

A_1 = 0.45*C+0.55*B
P 160 = 0.53*A+0.47*A_1
B_1 = midpoint A--C
Q 20 = extension B B_1 P P+A-B
T = extension A_1 Q B_1 P
X = extension A B P T
Y = extension A B Q T

A--B--C--cycle / 0.1 lightcyan / lightblue
circumcircle A C X / 0.05 yellow / lightred
circumcircle B C Y / 0.05 yellow / lightred
A--A_1 / lightblue
B--B_1 / lightblue
P--Q / blue
C--T / deepgreen
P_1 = second (circumcenter A X C) X P
Q_1 = second (circumcenter B Y C) Y Q
P_1--T--Q_1 / orange
*/
\end{asy}
