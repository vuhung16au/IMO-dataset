\begin{asy}
unitsize(7mm);

pair X = dir(240); pair Y = dir(0);
int[] t = {0,0,2,0,2,4,6};
for (int i=0; i<=6; ++i) {
  for (int j=0; j<=i; ++j) {
    filldraw(shift(i*X+j*Y)*scale(0.5)*unitcircle, (t[i]==j) ? lightred : white, black);
  }
}
label("$1$",0*X+0*Y);
label("$2$",1*X+0*Y);
label("$1$",1*X+1*Y);
label("$2$",2*X+0*Y);
label("$2$",2*X+1*Y);
label("$2$",2*X+2*Y);
label("$3$",3*X+0*Y);
label("$2$",3*X+1*Y);
label("$2$",3*X+2*Y);
label("$2$",3*X+3*Y);
label("$3$",4*X+0*Y);
label("$3$",4*X+1*Y);
label("$3$",4*X+2*Y);
label("$2$",4*X+3*Y);
label("$2$",4*X+4*Y);
label("$3$",5*X+0*Y);
label("$3$",5*X+1*Y);
label("$3$",5*X+2*Y);
label("$3$",5*X+3*Y);
label("$3$",5*X+4*Y);
label("$2$",5*X+5*Y);
label("$3$",6*X+0*Y);
label("$3$",6*X+1*Y);
label("$3$",6*X+2*Y);
label("$3$",6*X+3*Y);
label("$3$",6*X+4*Y);
label("$3$",6*X+5*Y);
label("$3$",6*X+6*Y);
\end{asy}
