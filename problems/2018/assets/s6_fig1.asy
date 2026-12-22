\begin{asy}
size(12cm);
pair A = (0,3);
pair B = (-8,0);
pair C = (0,-3);
pair D = (8,0);

pair X = (-5.6,7.8);
pair Y = reflect(circumcenter(A,C,X), circumcenter(D,B,X))*X;
pair Q = plain.intersectionpoints(circumcircle(A, Y, D), circumcircle(B, Y, C))[0];
pair P = conj(Q);

filldraw(A--B--C--D--cycle, opacity(0.1)+lightred, red);
draw(A--C, red);
draw(B--D, red);

draw(B--X--D, lightgreen);
draw(A--P--C, lightgreen);
draw(C--X--A, lightblue);
draw(B--P--D, lightblue);

draw(circumcircle(A, X, C), heavycyan);
draw(circumcircle(B, X, D), heavycyan);
draw(circumcircle(B, Q, C), lightcyan);
draw(circumcircle(A, Q, D), lightcyan);
draw(Q--P, red);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$D$", D, dir(D));
dot("$X$", X, dir(X));
dot("$Y$", Y, dir(Y));
dot("$Q$", Q, dir(Q));
dot("$P$", P, dir(P));

/* TSQ Source:

A = (0,3)
B = (-8,0)
C = (0,-3)
D = (8,0)

X = (-5.6,7.8)
Y = OP circumcircle A X C circumcircle B X D
Q = IP circumcircle A Y D circumcircle B Y C
P = conj(Q)

A--B--C--D--cycle 0.1 lightred / red
A--C red
B--D red

B--X--D lightgreen
A--P--C lightgreen
C--X--A lightblue
B--P--D lightblue

circumcircle A X C heavycyan
circumcircle B X D heavycyan
circumcircle B Q C lightcyan
circumcircle A Q D lightcyan
Q--P red

*/
\end{asy}
