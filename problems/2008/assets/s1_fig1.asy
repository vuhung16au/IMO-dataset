\begin{asy}
pair A = dir(110);
pair B = dir(210);
pair C = dir(330);
draw(A--B--C--cycle);

pair D = midpoint(B--C);
pair E = midpoint(C--A);
pair F = midpoint(A--B);
pair H = orthocenter(A, B, C);
draw(E--F);

pair X = reflect(E, F)*H;
path w1 = circle(E, abs(H-E));
path w2 = circle(F, abs(H-F));
pair B_1 = plain.intersectionpoints(w1, A--C)[0];
pair B_2 = plain.intersectionpoints(w1, A--C)[1];
pair C_1 = plain.intersectionpoints(w2, A--B)[0];
pair C_2 = plain.intersectionpoints(w2, A--B)[1];

pair T = projection(B, C)*A;
draw(A--T, dotted);
draw(w1);
draw(w2);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$D$", D, dir(D));
dot("$E$", E, dir(E));
dot("$F$", F, dir(F));
dot("$H$", H, 1.4*dir(-10));
dot("$X$", X, 1.4*dir(10));
dot("$B_1$", B_1, 1.5*dir(90));
dot("$B_2$", B_2, 1.2*dir(-10));
dot("$C_1$", C_1, 1.2*dir(120));
dot("$C_2$", C_2, dir(C_2));

/* TSQ Source:

A = dir 110
B = dir 210
C = dir 330
A--B--C--cycle

D = midpoint B--C
E = midpoint C--A
F = midpoint A--B
H = orthocenter A B C 1.4R-10
E--F

X = -H+2*foot H E F 1.4R10
! path w1 = Drawing(circle(E, abs(H-E)));
! path w2 = Drawing(circle(F, abs(H-F)));
B_1 = IP w1 A--C 1.5R90
B_2 = OP w1 A--C 1.2R-10
C_1 = IP w2 A--B 1.2R120
C_2 = OP w2 A--B

T := foot A B C
A--T dotted

*/
\end{asy}
