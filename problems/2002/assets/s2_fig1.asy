\begin{asy}
pair B = dir(0);
pair C = dir(180);
pair D = dir(37);
pair A = D*D;
pair E = dir(60)*A;
pair F = dir(-60)*A;
pair O = origin;
pair J = A+O-D;
filldraw(unitcircle, opacity(0.1)+lightcyan, heavycyan);

filldraw(A--B--C--cycle, opacity(0.1)+lightcyan, heavycyan);
draw(A--D, red);
draw(O--J, red);
filldraw(C--E--F--cycle, opacity(0.1)+green, heavygreen);
filldraw(A--E--O--F--cycle, opacity(0.1)+lightblue, blue);
draw(E--F, blue);
draw(A--O, blue);

dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$D$", D, dir(D));
dot("$A$", A, dir(A));
dot("$E$", E, dir(E));
dot("$F$", F, dir(F));
dot("$O$", O, dir(-90));
dot("$J$", J, dir(J));

/* TSQ Source:

B = dir 0
C = dir 180
D = dir 37
A = D*D
E = dir(60)*A
F = dir(-60)*A
O = origin R-90
J = A+O-D
unitcircle 0.1 lightcyan / heavycyan

A--B--C--cycle 0.1 lightcyan / heavycyan
A--D red
O--J red
C--E--F--cycle 0.1 green / heavygreen
A--E--O--F--cycle 0.1 lightblue / blue
E--F blue
A--O blue

*/
\end{asy}
