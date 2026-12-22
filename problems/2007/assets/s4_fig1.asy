\begin{asy}
pair C = dir(90);
pair R = -C;
pair X = dir(205);
pair Y = -conj(X);
pair Q = 0.41*R+0.59*C;
pair P = R+C-Q;
pair L = projection(C, X)*Q;
pair K = projection(C, Y)*P;
pair A = 2*L-C;
pair B = 2*K-C;
pair O = extension(L, Q, P, K);

filldraw(L--Q--X--cycle, opacity(0.1)+orange, dotted+orange);
filldraw(P--K--Y--cycle, opacity(0.1)+orange, dotted+orange);
draw(C--A--B--cycle, lightblue);
draw(A--X, lightblue);
draw(circumcircle(C, A, B), lightblue+dashed);
draw(C--R, deepgreen);
draw(X--R--Y, deepgreen);
draw(L--O, blue);
draw(P--K, blue);

dot("$C$", C, dir(C));
dot("$R$", R, dir(R));
dot("$X$", X, dir(180));
dot("$Y$", Y, dir(0));
dot("$Q$", Q, dir(45));
dot("$P$", P, dir(215));
dot("$L$", L, dir(L));
dot("$K$", K, dir(K));
dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$O$", O, dir(315));

/* TSQ Source:

C = dir 90
R = -C
X = dir 205 R180
Y = -conj(X) R0
Q = 0.41*R+0.59*C R45
P = R+C-Q R215
L = foot Q C X
K = foot P C Y
A = 2*L-C
B = 2*K-C
O = extension L Q P K R315

L--Q--X--cycle 0.1 orange / dotted orange
P--K--Y--cycle 0.1 orange / dotted orange
C--A--B--cycle lightblue
A--X lightblue
circumcircle C A B lightblue dashed
C--R deepgreen
X--R--Y deepgreen
L--O blue
P--K blue

*/
\end{asy}
