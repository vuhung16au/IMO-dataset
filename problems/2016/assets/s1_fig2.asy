\begin{asy}
pair F = dir(157);
pair C = -F;
pair B = conj(F);
pair M = origin;
pair A = dir(F-C)*abs(F-B)+F;

pair t(pair X) { return A + (X-A) * (F-A) / (B-A); }

pair D = t(C);
pair E = t(D);

pair X = E+M-A;

draw(E--F, lightgreen);
draw(D--M, lightgreen);
draw(B--D, lightblue);
draw(F--X, lightblue);
draw(M--E, lightblue);

filldraw(A--F--B--cycle, opacity(0.1)+red, gray);
filldraw(A--C--D--cycle, opacity(0.1)+orange, gray);
filldraw(A--E--D--cycle, opacity(0.1)+yellow, gray);
filldraw(F--B--C--cycle, opacity(0.1)+lightcyan, gray);

draw(A--E--X--M--cycle, heavygreen);

draw(circumcircle(E, F, X), lightgreen+dashed);
draw(circumcircle(A, B, D), orange);
draw(circumcircle(B, C, F), orange);

dot("$F$", F, dir(45));
dot("$C$", C, dir(C));
dot("$B$", B, dir(B));
dot("$M$", M, dir(260));
dot("$A$", A, dir(A));
dot("$D$", D, dir(60));
dot("$E$", E, dir(E));
dot("$X$", X, dir(X));

/* TSQ Source:

F = dir 157 R45
C = -F
B = conj(F)
M = origin R260
A = dir(F-C)*abs(F-B)+F

!pair t(pair X) { return A + (X-A) * (F-A) / (B-A); }

D = t(C) R60
E = t(D)

X = E+M-A

E--F lightgreen
D--M lightgreen
B--D lightblue
F--X lightblue
M--E lightblue

A--F--B--cycle 0.1 red / gray
A--C--D--cycle 0.1 orange / gray
A--E--D--cycle 0.1 yellow / gray
F--B--C--cycle 0.1 lightcyan / gray

A--E--X--M--cycle heavygreen

circumcircle E F X lightgreen dashed
circumcircle A B D orange
circumcircle B C F orange

*/
\end{asy}
