\begin{asy}
pair A = dir(110);
pair B = dir(180);
pair C = dir(0);
pair X = dir(90);
pair Y = dir(235);
pair Z = dir(325);

pair A_1 = projection(B, C)*(Y+Z-X);
pair B_1 = projection(C, A)*(Z+X-Y);
pair C_1 = projection(A, B)*(X+Y-Z);

filldraw(unitcircle, opacity(0.1)+gray, gray);
draw(C_1--X--B_1, red);
draw(A--B--C--cycle, gray);
filldraw(A_1--B_1--C_1--cycle, opacity(0.1)+cyan, heavycyan);
draw(Y--X--Z, orange);
draw(circumcircle(X, B_1, C_1), dashed+gray);
draw(X--A_1, red+dashed);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$X$", X, dir(X));
dot("$Y$", Y, dir(Y));
dot("$Z$", Z, dir(Z));
dot("$A_1$", A_1, dir(270));
dot("$B_1$", B_1, dir(B_1));
dot("$C_1$", C_1, dir(C_1));

/* TSQ Source:

A = dir 110
B = dir 180
C = dir 0
X = dir 90
Y = dir 235
Z = dir 325

A_1 = foot Y+Z-X B C R270
B_1 = foot Z+X-Y C A
C_1 = foot X+Y-Z A B

unitcircle 0.1 gray / gray
C_1--X--B_1 red
A--B--C--cycle gray
A_1--B_1--C_1--cycle 0.1 cyan / heavycyan
Y--X--Z orange
circumcircle X B_1 C_1 dashed gray
X--A_1 red dashed

*/
\end{asy}
