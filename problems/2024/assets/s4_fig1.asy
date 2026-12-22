\begin{asy}
size(11cm);
pair A = dir(105);
pair B = dir(200);
pair C = dir(340);
pair P = dir(270);
filldraw(unitcircle, opacity(0.1)+lightcyan, blue);
pair I = incenter(A, B, C);
filldraw(incircle(A, B, C), opacity(0.1)+lightcyan, blue);
draw(A--B--C--cycle, blue);
pair E = projection(C, A)*I;
pair F = projection(A, B)*I;
pair T = 2*I-A;
pair U = 2*I-E;
pair V = 2*I-F;
draw(U--T--V, deepgreen);
draw(B--T--C, red);
pair K = midpoint(A--B);
pair L = midpoint(A--C);
draw(K--I--L, red+dashed);
pair X = extension(U, T, B, C);
pair Y = extension(V, T, B, C);
draw(A--P, gray);
draw(circumcircle(B, X, P), gray+dashed);
draw(circumcircle(C, Y, P), gray+dashed);

dot("$A$", A, dir(A));
dot("$B$", B, dir(160));
dot("$C$", C, dir(20));
dot("$P$", P, dir(45));
dot("$I$", I, dir(250));
dot("$T$", T, dir(225));
dot("$K$", K, dir(K));
dot("$L$", L, dir(L));
dot("$X$", X, dir(X));
dot("$Y$", Y, dir(310));

/* --------------------------------+
| TSQX: by CJ Quines and Evan Chen |
| https://github.com/vEnhance/tsqx |
+----------------------------------+
!size(11cm);
A = dir 105
B 160 = dir 200
C 20 = dir 340
P 45 = dir 270
unitcircle / 0.1 lightcyan / blue
I 250 = incenter A B C
incircle A B C / 0.1 lightcyan / blue
A--B--C--cycle / blue
E := foot I C A
F := foot I A B
T 225 = 2*I-A
U := 2*I-E
V := 2*I-F
U--T--V / deepgreen
B--T--C / red
K = midpoint A--B
L = midpoint A--C
K--I--L / red dashed
X = extension U T B C
Y 310 = extension V T B C
A--P / gray
circumcircle B X P / gray dashed
circumcircle C Y P / gray dashed
*/
\end{asy}
