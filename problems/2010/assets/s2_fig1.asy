\begin{asy}
size(9cm);

pair A = dir(110);
pair B = dir(210);
pair C = dir(330);
pair D = dir(-90);
pair I = incenter(A, B, C);
pair I_A = 2*D-I;

pair E = dir(310);
pair K = -E+2*(projection(E, I)*origin);
pair H = B*C/E;
pair F = extension(B, C, A, H);
pair G = extension(D, K, I, F);
pair P = extension(A, F, D, G);
pair Q = extension(I, P, I_A, F);

draw(A--B--C--cycle, lightblue);
filldraw(unitcircle, opacity(0.1)+lightcyan, lightblue);

draw(A--I_A, lightblue);
draw(A--H--E--K--D--cycle, orange);
draw((D+0.3)--(D-0.3), orange);
draw(I--Q--I_A, red);
draw(I--F, blue);
pair T = extension(B, C, A, D);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$D$", D, dir(220));
dot("$I$", I, dir(10));
dot("$I_A$", I_A, dir(I_A));
dot("$E$", E, dir(E));
dot("$K$", K, dir(K));
dot("$H$", H, dir(H));
dot("$F$", F, dir(F));
dot("$G$", G, dir(350));
dot("$P$", P, dir(45));
dot("$Q$", Q, dir(Q));
dot("$T$", T, dir(T));

/* TSQ Source:

!size(9cm);

A = dir 110
B = dir 210
C = dir 330
D = dir -90 R220
I = incenter A B C R10
I_A = 2*D-I

E = dir 310
K = -E+2*foot origin E I
H = B*C/E
F = extension B C A H
G = extension D K I F R350
P = extension A F D G R45
Q = extension I P I_A F

A--B--C--cycle lightblue
unitcircle 0.1 lightcyan / lightblue

A--I_A lightblue
A--H--E--K--D--cycle orange
(D+0.3)--(D-0.3) orange
I--Q--I_A red
I--F blue
T = extension B C A D

*/
\end{asy}
