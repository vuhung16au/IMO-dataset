\begin{asy}
pair A = dir(110);
pair B = dir(210);
pair C = dir(330);
pair F = dir(190);
pair M = dir(160);
pair N = dir(40);
pair G = M*N/F;
pair K = projection(A, B)*F;
pair L = projection(A, C)*G;
pair D = -B+2*K;
pair E = -C+2*L;
pair X = M*M/F;
pair Y = N*N/G;
filldraw(unitcircle, opacity(0.1)+lightcyan, lightblue);
draw(D--B--C--E--cycle, lightblue);

draw(X--A, red);
draw(A--Y, pink);
draw(F--X, heavygreen);
draw(Y--G, heavygreen);
draw(F--G, dotted+blue);
draw(M--N, dotted+blue);
filldraw(A--X--F--D--cycle, opacity(0.1)+lightgreen, heavygreen);
filldraw(A--E--G--Y--cycle, opacity(0.1)+lightgreen, heavygreen);
draw(B--F, heavygreen);
draw(C--G, heavygreen);

draw(X--F, heavycyan+1);
draw(D--A--E, heavycyan+1);
draw(Y--G, heavycyan+1);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$F$", F, dir(F));
dot("$M$", M, dir(M));
dot("$N$", N, dir(N));
dot("$G$", G, dir(G));
dot("$D$", D, dir(160));
dot("$E$", E, dir(80));
dot("$X$", X, dir(X));
dot("$Y$", Y, dir(Y));

/* TSQ Source:

A = dir 110
B = dir 210
C = dir 330
F = dir 190
M = dir 160
N = dir 40
G = M*N/F
K := foot F A B
L := foot G A C
D = -B+2*K R160
E = -C+2*L R80
X = M*M/F
Y = N*N/G
unitcircle 0.1 lightcyan / lightblue
D--B--C--E--cycle lightblue

X--A red
A--Y pink
F--X heavygreen
Y--G heavygreen
F--G dotted blue
M--N dotted blue
A--X--F--D--cycle 0.1 lightgreen / heavygreen
A--E--G--Y--cycle 0.1 lightgreen / heavygreen
B--F heavygreen
C--G heavygreen

X--F heavycyan+1
D--A--E heavycyan+1
Y--G heavycyan+1

*/
\end{asy}
