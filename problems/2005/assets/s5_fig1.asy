\begin{asy}
size(10cm);
pair A = dir(120);
pair D = dir(210);
pair C = dir(330);
pair B = dir(80);
filldraw(A--D--B--C--cycle, opacity(0.2)+lightcyan, blue+1.2);

pair E = 0.8*B+0.2*C;
pair F = 0.8*D+0.2*A;

pair P = extension(A, C, B, D);
pair Q = extension(E, F, B, D);
pair R = extension(E, F, A, C);

draw(E--F, lightblue);

pair M = (A*B-C*D)/(A+B-C-D);

filldraw(circumcircle(P, Q, R), opacity(0.2)+yellow, red);
draw(circumcircle(A, P, D), lightblue);
draw(circumcircle(B, P, C), lightblue);
filldraw(circumcircle(F, A, R), opacity(0.1)+lightgreen, dotted+heavygreen);
filldraw(circumcircle(F, D, Q), opacity(0.1)+lightgreen, dotted+heavygreen);
filldraw(circumcircle(E, B, Q), opacity(0.1)+lightgreen, dotted+heavygreen);
filldraw(circumcircle(E, C, R), opacity(0.1)+lightgreen, dotted+heavygreen);

dot("$A$", A, dir(A));
dot("$D$", D, dir(240));
dot("$C$", C, dir(C));
dot("$B$", B, dir(B));
dot("$E$", E, dir(E));
dot("$F$", F, dir(F));
dot("$P$", P, 1.8*dir(95));
dot("$Q$", Q, dir(Q));
dot("$R$", R, dir(R));
dot("$M$", M, 1.4*dir(-30));

/* TSQ Source:

!size(10cm);
A = dir 120
D = dir 210 R240
C = dir 330
B = dir 80
A--D--B--C--cycle 0.2 lightcyan / blue+1.2

E = 0.8*B+0.2*C
F = 0.8*D+0.2*A

P = extension A C B D 1.8R95
Q = extension E F B D
R = extension E F A C

E--F lightblue

M = (A*B-C*D)/(A+B-C-D) 1.4R-30

circumcircle P Q R 0.2 yellow / red
circumcircle A P D lightblue
circumcircle B P C lightblue
circumcircle F A R 0.1 lightgreen / dotted heavygreen
circumcircle F D Q 0.1 lightgreen / dotted heavygreen
circumcircle E B Q 0.1 lightgreen / dotted heavygreen
circumcircle E C R 0.1 lightgreen / dotted heavygreen

*/
\end{asy}
