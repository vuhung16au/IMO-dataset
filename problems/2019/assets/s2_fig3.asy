\begin{asy}
pair C = dir(125);
pair A = dir(210);
pair B = dir(330);

pair A_1 = 0.25*C+0.75*B;
pair P = 0.59*A+0.41*A_1;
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
pair P_1 = -X+2*(projection(X, P)*circumcenter(A, X, C));
pair Q_1 = -Y+2*(projection(Y, Q)*circumcenter(B, Y, C));

pair P_2 = extension(P, X, C, B);
pair Q_2 = extension(Q, Y, C, A);
draw(P_2--T--Q_2, orange);
draw(P_2--C--Q_2, lightblue);

pair S = extension(C, T, A, B);
draw(C--T, deepgreen);

draw(P_2--Q_2, dashed+blue);

dot("$C$", C, dir(30));
dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$A_1$", A_1, dir(30));
dot("$P$", P, dir(170));
dot("$B_1$", B_1, dir(B_1));
dot("$Q$", Q, dir(10));
dot("$T$", T, dir(T));
dot("$X$", X, dir(X));
dot("$Y$", Y, dir(Y));
dot("$P_1$", P_1, dir(180));
dot("$Q_1$", Q_1, dir(320));
dot("$P_2$", P_2, dir(P_2));
dot("$Q_2$", Q_2, dir(Q_2));
dot("$S$", S, dir(S));

/* --------------------------------+
| TSQX: by Evan Chen and CJ Quines |
| https://github.com/vEnhance/tsqx |
+----------------------------------+
C 30 = dir 125
A = dir 210
B = dir 330

A_1 30 = 0.25*C+0.75*B
P 170 = 0.59*A+0.41*A_1
B_1 = midpoint A--C
Q 10 = extension B B_1 P P+A-B
T = extension A_1 Q B_1 P
X = extension A B P T
Y = extension A B Q T

A--B--C--cycle / 0.1 lightcyan / lightblue
circumcircle A C X / 0.05 yellow / lightred
circumcircle B C Y / 0.05 yellow / lightred
A--A_1 / lightblue
B--B_1 / lightblue
P--Q / blue
P_1 180 = second (circumcenter A X C) X P
Q_1 320 = second (circumcenter B Y C) Y Q

P_2 = extension P X C B
Q_2 = extension Q Y C A
P_2--T--Q_2 / orange
P_2--C--Q_2 / lightblue

S = extension C T A B
C--T / deepgreen

P_2--Q_2 / dashed blue
*/
\end{asy}
