\begin{asy}
import geometry;

size(9cm);
pair A = (-0.50099,1.69422);
pair B = (-1.8,-0.6);
pair C = (0.09182,-1.79600);
pair D = (1.55802,-0.60384);
pair P = (-1.04359,-0.19363);

draw(circumcircle(A,B,C), gray+dashed);
filldraw(A--B--C--D--cycle, opacity(0.2)+yellow, black);
draw(B--D);
draw(A--C);

draw(C--P--A, brown);
draw(B--P--D, gray);

markangle(radius=15, n=2, P, A, C, red, StickIntervalMarker(1,1, red));
markangle(radius=15, n=2, A, C, P, red, StickIntervalMarker(1,1, red));
markangle(radius=10, n=3, A, P, B, deepgreen, StickIntervalMarker(1,2, deepgreen));
markangle(radius=10, n=3, C, P, D, deepgreen, StickIntervalMarker(1,1, deepgreen));
markangle(radius=12, n=1, B, A, C, blue);
markangle(radius=12, n=1, C, B, D, blue);
markangle(radius=12, n=1, D, C, A, blue);
markangle(radius=12, n=1, A, D, B, blue);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$D$", D, dir(D));
dot("$P$", P, dir(45));
\end{asy}
