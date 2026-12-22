\begin{asy}
pair D = dir(115);
pair E = dir(210);
pair F = dir(330);
pair N = midpoint(E--F);
pair M = -D+2*(projection(D, N)*origin);
pair Rp = -D;
pair B = 2*D*F/(D+F);
pair C = 2*D*E/(D+E);
pair X = extension(E, F, B, B+M-F);
pair Y = extension(E, F, C, C+M-E);
pair Q = extension(B, X, C, Y);
pair P = extension(N, Rp, M, Q);

pair R = E*F/Rp;
pair Mp = E*F/M;
pair A = 2*E*F/(E+F);
pair Z = extension(P, M, D, Rp);

filldraw(unitcircle, opacity(0.1)+lightred, red);
draw(D--E--F--cycle, red);
draw(E--A--F, orange);
draw(P--M);
draw(D--M, lightred);
// E--D--C orange
draw(P--Rp, deepgreen);

draw(A--Z, lightblue);
draw(P--Z--D, blue);
draw(P--A--D, deepcyan);

dot("$D$", D, dir(D));
dot("$E$", E, dir(E));
dot("$F$", F, dir(F));
dot("$N$", N, dir(N));
dot("$M$", M, dir(M));
dot("$R'$", Rp, dir(Rp));
dot("$Q$/$W$", Q, dir(Q));
dot("$P$/$V$", P, dir(200));
dot("$R$", R, dir(R));
dot("$M'$", Mp, dir(Mp));
dot("$A$", A, dir(A));

/* TSQ Source:

D = dir 115
E = dir 210
F = dir 330
N = midpoint E--F
M = -D+2*foot origin D N
R' = -D
B := 2*D*F/(D+F)
C := 2*D*E/(D+E)
X := extension E F B B+M-F R270
Y := extension E F C C+M-E R270
Q = extension B X C Y
P = extension N Rp M Q R200

R = E*F/Rp
M' = E*F/M
A = 2*E*F/(E+F)
Z := extension P M D Rp

unitcircle 0.1 lightred / red
D--E--F--cycle red
E--A--F orange
P--M
D--M lightred
// E--D--C orange
P--Rp deepgreen

A--Z lightblue
P--Z--D blue
P--A--D deepcyan

*/
\end{asy}
