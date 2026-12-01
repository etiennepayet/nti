%query: app3(i,o,i,o).
app3(Xs,Ys,Zs,Ts) :- app(Xs,Ys,Us), app(Us,Zs,Ts).
app([],Ys,Ys).
app([X|Xs],Ys,[X|Zs]) :- app(Xs,Ys,Zs).
