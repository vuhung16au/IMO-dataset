\begin{asy}
pair A = dir(110);
pair B = dir(200);
pair D = dir(-20);
pair C = -A;
pair H = projection(B, D)*A;
pair Cs = -C+2*(projection(C, H)*origin);
pair As = -A+2*(projection(A, H)*origin);

filldraw(unitcircle, opacity(0.1)+lightcyan, lightblue);
draw(A--B--C--D--cycle, lightblue);

pair M = midpoint(B--As);
pair N = midpoint(D--As);

pair U = plain.intersectionpoints(Cs--N, circumcircle(D, H, As))[0];
pair V = plain.intersectionpoints(Cs--M, circumcircle(B, H, As))[0];
pair Ss = D+As-U;
pair Ts = B+As-V;
pair T = extension(Ts, H, A, D);
pair S = extension(Ss, H, A, B);

pair O_D = circumcenter(C, H, T);

filldraw(circumcircle(C, H, T), opacity(0.1)+yellow, red);
pair P = extension(A, H, O_D, midpoint(T--H));
draw(A--H, lightblue);
draw(B--D, lightblue);

draw(H--C--T--cycle, red);
draw(H--O_D, lightblue);
draw(P--O_D, heavygreen);

dot("$A$", A, dir(A));
dot("$B$", B, dir(B));
dot("$D$", D, dir(D));
dot("$C$", C, dir(C));
dot("$H$", H, dir(H));
dot("$T$", T, dir(80));
dot("$S$", S, dir(S));
dot("$O_D$", O_D, dir(45));
dot("$P$", P, dir(45));

/* TSQ Source:

A = dir 110
B = dir 200
D = dir -20
C = -A
H = foot A B D
C* := -C+2*foot origin H C R80
A* := -A+2*foot origin A H

unitcircle 0.1 lightcyan / lightblue
A--B--C--D--cycle lightblue

M := midpoint B--As
N := midpoint D--As

U := IP Cs--N circumcircle D H As
V := IP Cs--M circumcircle B H As
S* := D+As-U
T* := B+As-V
T = extension Ts H A D R80
S = extension Ss H A B

O_D = circumcenter C H T R45

circumcircle C H T 0.1 yellow / red
P = extension A H O_D midpoint T--H R45
A--H lightblue
B--D lightblue

H--C--T--cycle red
H--O_D lightblue
P--O_D heavygreen

*/
\end{asy}
