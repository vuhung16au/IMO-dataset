\begin{asy}
pair O = origin;
pair P = dir(118);
pair A = dir(190);
pair B = dir(350);
pair C = extension(P/dir(64), B, P, B*dir(192));
pair D = extension(P*dir(36), A, P, A/dir(108));

filldraw(unitcircle, opacity(0.1)+lightcyan, blue+dotted);
filldraw(A--B--C--D--cycle, opacity(0.1)+yellow, gray);
filldraw(P--A--B--cycle, opacity(0.1)+lightcyan, blue);
draw(circumcircle(P, O, B), lightred);
draw(circumcircle(P, O, D), lightred);
draw(D--P--C, gray);

draw(D--O--C, dashed+red);

dot("$O$", O, dir(270));
dot("$P$", P, dir(P));
dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$D$", D, dir(D));

/* TSQ Source:

O = origin R270
P = dir 118
A = dir 190
B = dir 350
C = extension P/dir(64) B P B*dir(192)
D = extension P*dir(36) A P A/dir(108)

unitcircle 0.1 lightcyan / blue dotted
A--B--C--D--cycle 0.1 yellow / gray
P--A--B--cycle 0.1 lightcyan / blue
circumcircle P O B lightred
circumcircle P O D lightred
D--P--C gray

D--O--C dashed red

*/
\end{asy}
