\begin{asy}
size(12cm);
pair Y = dir(116.9642725);
pair X = dir(76.9642725);
pair B = dir(175.9642725);
pair E = dir(24.9642725);
pair A = extension(X, E, B, Y);
pair T = extension(X, B, E, Y);
pair D = T+(B-T)*dir(83);
pair C = T+(E-T)*dir(-83);
pair Q = extension(C, T, A, B);
pair S = extension(D, T, A, E);
pair P = extension(C, D, A, B);
pair R = extension(C, D, A, E);
pair L = extension(D, T, A, B);
pair K = extension(C, T, A, E);

filldraw(B--T--C--cycle, opacity(0.1)+yellow, 0.1+yellow);
filldraw(D--T--E--cycle, opacity(0.1)+yellow, 0.1+yellow);

filldraw(B--T--Q--cycle, opacity(0.1)+lightred, red);
filldraw(E--T--S--cycle, opacity(0.1)+lightcyan, blue);
draw(T--X, blue);
draw(T--Y, red);
draw(circumcircle(L, K, Q), gray);
draw(circumcircle(P, Q, R), dotted);
draw(T--D, red+dashed);
draw(T--C, blue+dashed);
draw(K--L, gray);
draw(B--P--R--E, gray);
draw(B--C, dotted);
draw(D--E, dotted);

dot("$Y$", Y, dir(Y));
dot("$X$", X, dir(60));
dot("$B$", B, dir(B));
dot("$E$", E, dir(E));
dot("$A$", A, dir(A));
dot("$T$", T, 1.8*dir(280));
dot("$D$", D, dir(270));
dot("$C$", C, dir(270));
dot("$Q$", Q, dir(Q));
dot("$S$", S, dir(S));
dot("$P$", P, dir(P));
dot("$R$", R, dir(R));
dot("$L$", L, 1.4*dir(200));
dot("$K$", K, 1.4*dir(355));

/* TSQ Source:

!size(12cm);
Y = dir 116.9642725
X = dir 76.9642725 R60
B = dir 175.9642725
E = dir 24.9642725
A = extension X E B Y
T = extension X B E Y 1.8R280
D = T+(B-T)*dir(83) R270
C = T+(E-T)*dir(-83) R270
Q = extension C T A B
S = extension D T A E
P = extension C D A B
R = extension C D A E
L = extension D T A B 1.4R200
K = extension C T A E 1.4R355

B--T--C--cycle 0.1 yellow / 0.1 yellow
D--T--E--cycle 0.1 yellow / 0.1 yellow

B--T--Q--cycle 0.1 lightred / red
E--T--S--cycle 0.1 lightcyan / blue
T--X blue
T--Y red
circumcircle L K Q gray
circumcircle P Q R dotted
T--D red dashed
T--C blue dashed
K--L gray
B--P--R--E gray
B--C dotted
D--E dotted

*/
\end{asy}
