\begin{asy}
size(5cm);
draw((1,5)--(1,2)--(4,2), lightgreen);
for (int i=0; i<=6; ++i) {
for (int j=0; j<=6-i; ++j) {
dot( (i,j), blue+1.5 );
}
}
dot( (0,0), red+3 );
dot( (1,0), red+3 );
dot( (2,0), red+3 );
dot( (3,0), red+3 );
dot( (0,1), red+3 );
dot( (1,1), red+3 );
dot( (0,2), red+3 );
dot( (1,2), red+4 );
dot( (0,3), red+3 );
dot( (0,4), red+3 );
draw(circle( (1,2), 0.2 ), red );
\end{asy}
