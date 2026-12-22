\begin{asy}
size(14cm);
pair A = dir(90);
pair B = dir(210);
pair C = dir(330);
real s = abs(B-C)/2;
pair A_1 = midpoint(B--C) + dir(A) * s*Tan(11);
pair B_1 = midpoint(C--A) + dir(B) * s*Tan(13);
pair C_1 = midpoint(A--B) + dir(C) * s*Tan(6);
pair A_1 = A_1;
pair B_1 = B_1;
pair C_1 = C_1;
pair O = origin;
filldraw(A--B--C--cycle, opacity(0.1)+lightcyan, blue);
draw(A--A_1, blue);
draw(B--B_1, blue);
draw(C--C_1, blue);
pair A_2 = extension(B, C_1, B_1, C);
pair B_2 = extension(C, A_1, C_1, A);
pair C_2 = extension(A, B_1, B, A_1);
draw(B--A_2--C, lightred);
draw(C--B_2--A, lightred);
draw(A--C_2--B, lightred);
markangle("$\alpha$", n=1, radius=32.0, C, B, A_1, deepgreen);
markangle("$\alpha$", n=1, radius=32.0, A_1, C, B, deepgreen);
markangle("$\beta$",  n=2, radius=56.0, A, C, B_1, deepgreen);
markangle("$\beta$",  n=2, radius=56.0, B_1, A, C, deepgreen);
markangle("$\gamma$", n=3, radius=64.0, B, A, C_1, deepgreen);
markangle("$\gamma$", n=3, radius=64.0, C_1, B, A, deepgreen);

draw(circumcircle(B_1, C_1, B_2), gray);
draw(circumcircle(C_1, A_1, C_2), gray);
draw(circumcircle(A_1, B_1, A_2), gray);

pair Z = A_1;
pair X = -Z+2*(projection(A, O)*circumcenter(A_1, A_2, B_1));
pair Y = -Z+2*(projection(A, O)*circumcenter(A_1, A_2, C_1));

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$A_1$", A_1, dir(A_1));
dot("$B_1$", B_1, dir(B_1));
dot("$C_1$", C_1, dir(C_1));
dot("$O$", O, 1.4*dir(240));
dot("$A_2$", A_2, dir(A_2));
dot("$B_2$", B_2, dir(B_2));
dot("$C_2$", C_2, dir(320));
dot("$X$", X, 1.7*dir(295));
dot("$Y$", Y, dir(55));

/* --------------------------------+
| TSQX: by CJ Quines and Evan Chen |
| https://github.com/vEnhance/tsqx |
+----------------------------------+
!size(14cm);
A = dir 90
B = dir 210
C = dir 330
!real s = abs(B-C)/2;
!pair A_1 = midpoint(B--C) + dir(A) * s*Tan(11);
!pair B_1 = midpoint(C--A) + dir(B) * s*Tan(13);
!pair C_1 = midpoint(A--B) + dir(C) * s*Tan(6);
A_1 = A_1
B_1 = B_1
C_1 = C_1
O 1.4R240 = origin
A--B--C--cycle / 0.1 lightcyan / blue
A--A_1 / blue
B--B_1 / blue
C--C_1 / blue
A_2 = extension B C_1 B_1 C
B_2 = extension C A_1 C_1 A
C_2 320 = extension A B_1 B A_1
B--A_2--C / lightred
C--B_2--A / lightred
A--C_2--B / lightred
!markangle("$\alpha$", n=1, radius=32.0, C, B, A_1, deepgreen);
!markangle("$\alpha$", n=1, radius=32.0, A_1, C, B, deepgreen);
!markangle("$\beta$",  n=2, radius=56.0, A, C, B_1, deepgreen);
!markangle("$\beta$",  n=2, radius=56.0, B_1, A, C, deepgreen);
!markangle("$\gamma$", n=3, radius=64.0, B, A, C_1, deepgreen);
!markangle("$\gamma$", n=3, radius=64.0, C_1, B, A, deepgreen);
circumcircle B_1 C_1 B_2 / gray
circumcircle C_1 A_1 C_2 / gray
circumcircle A_1 B_1 A_2 / gray
Z := A_1
X 1.7R295 = -Z+2*foot (circumcenter A_1 A_2 B_1) A O
Y 55 = -Z+2*foot (circumcenter A_1 A_2 C_1) A O
*/

\end{asy}
