\begin{asy}
size(10cm);
pair A = dir(105);
pair B = dir(200);
pair C = dir(340);
real r = 1.337;

pair F = plain.intersectionpoints(circle(A, r), unitcircle)[0];
pair G = plain.intersectionpoints(circle(A, r), unitcircle)[1];
pair D = plain.intersectionpoints(circle(A, r), B--C)[0];
pair E = plain.intersectionpoints(circle(A, r), B--C)[1];

pair K = plain.intersectionpoints(circumcircle(B, D, F), A--B)[0];
pair L = plain.intersectionpoints(circumcircle(C, E, G), A--C)[0];
draw(unitcircle, orange);
draw(arc(A,r,160,380), orange);
filldraw(A--B--C--cycle, opacity(0.1)+lightred, red);
pair X = extension(F, K, G, L);
draw(F--G, red);
draw(F--X--G, lightblue);

pair F_2 = plain.intersectionpoints(circumcircle(B, F, D), F--G)[0];
pair G_2 = plain.intersectionpoints(F--G, circumcircle(C, E, G))[0];
filldraw(circumcircle(B, F, D), opacity(0.1)+yellow, lightblue);
filldraw(circumcircle(C, E, G), opacity(0.1)+yellow, lightblue);

draw(B--F_2--D--F--cycle, lightcyan);
draw(C--G_2--E--G--cycle, lightcyan);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$F$", F, dir(F));
dot("$G$", G, dir(G));
dot("$D$", D, dir(D));
dot("$E$", E, dir(E));
dot("$K$", K, dir(100));
dot("$L$", L, dir(L));
dot("$X$", X, dir(X));
dot("$F_2$", F_2, dir(70));
dot("$G_2$", G_2, dir(G_2));

/* TSQ Source:

A = dir 105
B = dir 200
C = dir 340
! real r = 1.337;

F = IP CR A r unitcircle
G = OP CR A r unitcircle
D = IP CR A r B--C
E = OP CR A r B--C

K = IP circumcircle B D F A--B R100
L = IP circumcircle C E G A--C
unitcircle orange
!draw(arc(A,r,160,380), orange);
A--B--C--cycle 0.1 lightred / red
X = extension F K G L
F--G red
F--X--G lightblue

F_2 = IP circumcircle B F D F--G R70
G_2 = IP F--G circumcircle C E G
circumcircle B F D 0.1 yellow / lightblue
circumcircle C E G 0.1 yellow / lightblue

B--F_2--D--F--cycle lightcyan
C--G_2--E--G--cycle lightcyan

*/
\end{asy}
