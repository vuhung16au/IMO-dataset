\begin{asy}
pair D = dir(115);
pair E = dir(210);
pair F = dir(330);
pair As = midpoint(E--F);
pair G = -D;
pair I = origin;
pair A = 2*E*F/(E+F);

pair R = -E*F/D;
pair P = -R+2*(projection(R, A)*I);

pair T = extension(D, I, A, E-F+A);

pair Bs = midpoint(D--F);
pair Cs = midpoint(D--E);
pair M = midpoint(As--D);
pair Qs = plain.intersectionpoints(circumcircle(Cs, P, E), circumcircle(Bs, P, F))[1];

filldraw(unitcircle, opacity(0.1)+lightcyan, deepcyan);
draw(D--E--F--cycle, deepcyan);
draw(E--A--F, lightblue);
draw(P--G, deepgreen);
draw(D--T, lightblue);
draw(A--T, lightblue);
draw(A--P, lightblue);
pair Ts = projection(D, T)*As;
draw(As--Ts, lightred);
draw(Qs--Bs, lightred+dashed);
draw(D--As, lightblue);

filldraw(circumcircle(P, Cs, E), opacity(0.05)+yellow, lightred);
filldraw(circumcircle(P, Bs, F), opacity(0.05)+yellow, lightred);

draw(circle(M, abs(D-M)), lightgreen);
draw(M--I, deepgreen);

clip(box((-1.8,-2.2), (2,2)));
filldraw(circumcircle(P, I, Ts), opacity(0.1)+orange, red+dashed);

dot("$D$", D, dir(D));
dot("$E$", E, dir(E));
dot("$F$", F, dir(F));
dot("$A^\ast$", As, dir(225));
dot("$G$", G, dir(245));
dot("$I$", I, dir(45));
dot("$A$", A, dir(A));
dot("$R$", R, dir(R));
dot("$P$", P, dir(P));
dot("$T$", T, dir(T));
dot("$B^\ast$", Bs, dir(Bs));
dot("$C^\ast$", Cs, dir(45));
dot("$M$", M, dir(225));
dot("$Q^\ast$", Qs, dir(Qs));
dot("$T^\ast$", Ts, dir(45));

/* TSQ Source:

D = dir 115
E = dir 210
F = dir 330
A* = midpoint E--F R225
G = -D R245
I = origin R45
A = 2*E*F/(E+F)

R = -E*F/D
P = -R+2*foot I R A

T = extension D I A E-F+A

B* = midpoint D--F
C* = midpoint D--E R45
M = midpoint As--D R225
Q* = OP circumcircle Cs P E circumcircle Bs P F

unitcircle 0.1 lightcyan / deepcyan
D--E--F--cycle deepcyan
E--A--F lightblue
P--G deepgreen
D--T lightblue
A--T lightblue
A--P lightblue
T* = foot As D T R45
As--Ts lightred
Qs--Bs lightred dashed
D--As lightblue

circumcircle P Cs E 0.05 yellow / lightred
circumcircle P Bs F 0.05 yellow / lightred

CP M D lightgreen
M--I deepgreen

!clip(box((-1.8,-2.2), (2,2)));
circumcircle P I Ts 0.1 orange / red dashed

*/
\end{asy}
