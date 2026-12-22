\begin{asy}
    size(5cm);
    draw(unitcircle);
    draw(dir(140)--dir(220), blue+dotted);
    draw(dir(250)--dir(110), blue+dotted);
    draw(dir(340)--dir(20), blue+dotted);
    draw(dir(60)--dir(300), blue+dotted);
    draw(dir(220)--dir(60), lightred);
    draw(dir(340)--dir(110), lightred);
    draw(dir(140)--dir(300), orange+dashed);
    draw(dir(250)--dir(20), orange+dashed);
    dot("$0$", dir(140), dir(140));
    dot("$n$", dir(220), dir(220), red);
    dot("$n-a$", dir(250), dir(250));
    dot("$n-c$", dir(300), dir(300));
    dot("$b$", dir(340), dir(340));
    dot("$n-b$", dir(20), dir(20));
    dot("$c$", dir(60), dir(60));
    dot("$a$", dir(110), dir(110));
  \end{asy}
