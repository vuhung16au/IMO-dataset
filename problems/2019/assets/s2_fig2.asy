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
pair P_1 = -X+2*(projection(X, P)*circumcenter(A, X, C));
pair Q_1 = -Y+2*(projection(Y, Q)*circumcenter(B, Y, C));
pair A_2 = -A+2*(projection(A, P)*origin);
pair B_2 = -B+2*(projection(B, Q)*origin);
filldraw(unitcircle, opacity(0.1)+lightcyan, lightblue);

draw(A--A_2, lightblue);
draw(B--B_2, lightblue);

filldraw(circumcircle(C, B_1, B_2), opacity(0.05)+orange, red);
filldraw(circumcircle(C, A_1, A_2), opacity(0.05)+orange, red);
draw(P_1--P--Q--Q_1, blue);
filldraw(circumcircle(P, Q, Q_1), opacity(0.1)+yellow, deepgreen+dashed);

dot("$C$", C, dir(C));
dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$A_1$", A_1, dir(A_1));
dot("$P$", P, dir(270));
dot("$B_1$", B_1, dir(B_1));
dot("$Q$", Q, dir(270));
dot("$P_1$", P_1, dir(P_1));
dot("$Q_1$", Q_1, dir(Q_1));
dot("$A_2$", A_2, dir(A_2));
dot("$B_2$", B_2, dir(B_2));

/* --------------------------------+
| TSQX: by Evan Chen and CJ Quines |
| https://github.com/vEnhance/tsqx |
+----------------------------------+
C = dir 110
A = dir 210
B = dir 330

A_1 = 0.45*C+0.55*B
P 270 = 0.53*A+0.47*A_1
B_1 = midpoint A--C
Q 270 = extension B B_1 P P+A-B
T := extension A_1 Q B_1 P
X := extension A B P T
Y := extension A B Q T

A--B--C--cycle / 0.1 lightcyan / lightblue
P_1 = second (circumcenter A X C) X P
Q_1 = second (circumcenter B Y C) Y Q
A_2 = second origin A P
B_2 = second origin B Q
unitcircle / 0.1 lightcyan / lightblue

A--A_2 / lightblue
B--B_2 / lightblue

circumcircle C B_1 B_2 / 0.05 orange / red
circumcircle C A_1 A_2 / 0.05 orange / red
P_1--P--Q--Q_1 / blue
circumcircle P Q Q_1 / 0.1 yellow / deepgreen dashed
*/
\end{asy}
