\begin{asy}
unitsize(0.5 cm);
filldraw(unitsquare, white, black);
filldraw(shift(0,1)*unitsquare, white, black);
filldraw(shift(0,2)*unitsquare, white, black);
filldraw(shift(1,2)*unitsquare, white, black);
filldraw(shift(2,1)*unitsquare, white, black);
filldraw(shift(2,2)*unitsquare, white, black);

filldraw(shift(1,0)*unitsquare, gray, black);
filldraw(shift(1,1)*unitsquare, gray, black);
filldraw(shift(1,-1)*unitsquare, gray, black);
filldraw(shift(0,-1)*unitsquare, gray, black);
filldraw(shift(-1,-1)*unitsquare, gray, black);
filldraw(shift(-1,0)*unitsquare, gray, black);
\end{asy}
