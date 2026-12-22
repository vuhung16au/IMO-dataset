\begin{asy}
unitsize(0.5cm);
import graph;
pair A=(-2.5,6), B=(-5.2,-3.9), C=(5.2,-3.9), D=(-4,0.5), E=(1,1.5), F=(-6.39,-1.21), G=(6.36,1.33), J=(3.19,5.66), K=(-6.27,1.72);
draw(Circle((0,0),6.5)); draw(A--B--C--A); draw(B--F--J--A--K--G--C); draw(Circle(A,5.7),dashed);
dot(A); dot(B); dot(C); dot(D); dot(E); dot(F); dot(G); dot(J); dot(K);
label("$A$",A,N);
label("$B$",B,SW);
label("$C$",C,SE);
label("$D$",D,SSE);
label("$E$",E,S);
label("$F$",F,W);
label("$G$",G,E);
label("$J$",J,ENE);
label("$K$",K,WSW);
\end{asy}
