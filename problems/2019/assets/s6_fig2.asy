\begin{asy}
pair D = dir(105);
pair E = dir(200);
pair F = dir(340);
pair M = dir(275);
pair N = extension(D, M, E, F);
pair Rp = -D;
pair B = 2*D*F/(D+F);
pair C = 2*D*E/(D+E);
pair X = extension(E, F, B, B+M-F);
pair Y = extension(E, F, C, C+M-E);
pair W = extension(B, X, C, Y);
pair V = extension(N, Rp, M, W);

filldraw(unitcircle, opacity(0.1)+lightred, red);
draw(D--E--F--cycle, red);
draw(E--C--D--B--F, orange);
draw(V--M);
draw(X--B, deepgreen);
draw(C--Y, deepgreen);
draw(E--M--F, heavygreen);
draw(D--M, lightred);
draw(V--M, blue);
filldraw(circumcircle(C, W, V), opacity(0.1)+lightcyan, blue);
filldraw(circumcircle(B, W, V), opacity(0.1)+lightcyan, blue);
draw(V--Rp, gray+dotted);

dot("$D$", D, dir(D));
dot("$E$", E, dir(E));
dot("$F$", F, dir(F));
dot("$M$", M, dir(M));
dot("$N$", N, dir(N));
dot("$R'$", Rp, dir(Rp));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$X$", X, dir(270));
dot("$Y$", Y, dir(270));
dot("$W$", W, dir(W));
dot("$V$", V, dir(200));

/* TSQ Source:

D = dir 105
E = dir 200
F = dir 340
M = dir 275
N = extension D M E F
R' = -D
B = 2*D*F/(D+F)
C = 2*D*E/(D+E)
X = extension E F B B+M-F R270
Y = extension E F C C+M-E R270
W = extension B X C Y
V = extension N Rp M W R200

unitcircle 0.1 lightred / red
D--E--F--cycle red
E--C--D--B--F orange
V--M
X--B deepgreen
C--Y deepgreen
E--M--F heavygreen
D--M lightred
V--M blue
circumcircle C W V 0.1 lightcyan / blue
circumcircle B W V 0.1 lightcyan / blue
V--Rp gray dotted

*/
\end{asy}
