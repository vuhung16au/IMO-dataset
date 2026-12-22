\begin{asy}
pair A = dir(130);
pair B = dir(210);
pair C = dir(330);
pair H = A+B+C;
pair M = projection(A, B)*C;
pair N = projection(A, C)*B;
pair O = midpoint(B--C);
pair R = extension(A, incenter(A, B, C), O, midpoint(M--N));
pair T = extension(H, R, B, C);
filldraw(A--B--C--cycle, opacity(0.1)+lightblue, blue);
draw(B--N, blue);
draw(C--M, blue);
filldraw(circumcircle(A, M, N), opacity(0.1)+lightgreen, heavygreen);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$C$", C, dir(C));
dot("$H$", H, dir(270));
dot("$M$", M, dir(M));
dot("$N$", N, dir(0));
dot("$O$", O, dir(O));
dot("$R$", R, dir(315));
// dot("$T$", T, dir(T));

/* TSQ Source:

A = dir 130
B = dir 210
C = dir 330
H = A+B+C
M = foot C A B
N = foot B A C
O = midpoint B--C
R = extension A incenter A B C O midpoint M--N
T = extension H R B C
A--B--C--cycle 0.1 lightblue / blue
B--N blue
C--M blue
circumcircle A M N 0.1 lightgreen / heavygreen
R--T--B blue

*/
\end{asy}
