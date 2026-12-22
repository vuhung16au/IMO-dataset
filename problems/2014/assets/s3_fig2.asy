\begin{asy}
pair A = dir(100);
pair B = dir(200);
pair D = dir(-20);
pair C = -A;
pair H = projection(B, D)*A;
pair Cs = -C+2*(projection(C, H)*origin);
pair As = -A+2*(projection(A, H)*origin);

filldraw(unitcircle, opacity(0.1)+lightcyan, lightblue);
draw(A--B--C--D--cycle, lightblue);

filldraw(circumcircle(B, H, As), opacity(0.1)+lightgreen, dotted+heavygreen);
filldraw(circumcircle(D, H, As), opacity(0.1)+lightgreen, dotted+heavygreen);

pair M = midpoint(B--As);
pair N = midpoint(D--As);

pair U = plain.intersectionpoints(Cs--N, circumcircle(D, H, As))[0];
pair V = plain.intersectionpoints(Cs--M, circumcircle(B, H, As))[0];
pair Ss = D+As-U;
pair Ts = B+As-V;
pair T = extension(Ts, H, A, D);
pair S = extension(Ss, H, A, B);

draw(Ts--Cs--Ss, heavygreen);
draw(Ts--Ss, red);
draw(B--D, lightblue);
draw(A--As, lightblue);
draw(A--B--As--D--cycle, lightblue);
draw(C--Cs--A--cycle, lightblue);

draw(S--Ss, dotted+blue);
draw(T--Ts, dotted+blue);
draw(M--N, red);

filldraw(circumcircle(As, M, N), opacity(0.1)+lightred, red+dashed);
filldraw(circumcircle(As, H, Cs), opacity(0.1)+pink, purple+dashed);
clip(box((-1.4,-1.4),(2,2)));

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$D$", D, dir(D));
dot("$C$", C, dir(C));
dot("$H$", H, dir(H));
dot("$C^\ast$", Cs, dir(80));
dot("$A^\ast$", As, dir(As));
dot("$M$", M, dir(M));
dot("$N$", N, dir(N));
dot("$S^\ast$", Ss, dir(Ss));
dot("$T^\ast$", Ts, dir(Ts));
dot("$T$", T, dir(50));
dot("$S$", S, dir(S));

/* TSQ Source:

A = dir 100
B = dir 200
D = dir -20
C = -A
H = foot A B D
C* = -C+2*foot origin H C R80
A* = -A+2*foot origin A H

unitcircle 0.1 lightcyan / lightblue
A--B--C--D--cycle lightblue

circumcircle B H As 0.1 lightgreen / dotted heavygreen
circumcircle D H As 0.1 lightgreen / dotted heavygreen

M = midpoint B--As
N = midpoint D--As

U := IP Cs--N circumcircle D H As
V := IP Cs--M circumcircle B H As
S* = D+As-U
T* = B+As-V
T = extension Ts H A D R50
S = extension Ss H A B

Ts--Cs--Ss heavygreen
Ts--Ss red
B--D lightblue
A--As lightblue
A--B--As--D--cycle lightblue
C--Cs--A--cycle lightblue

S--Ss dotted blue
T--Ts dotted blue
M--N red

circumcircle As M N 0.1 lightred / red dashed
circumcircle As H Cs 0.1 pink / purple dashed
!clip(box((-1.4,-1.4),(2,2)));

*/
\end{asy}
