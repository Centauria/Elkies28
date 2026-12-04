default(parisize,512000000);
default(parisizemax,1000000000);
default(echo,0);
h=x^3-35676022072134269484503481261046298223875964999429256003*x-81734190921553911625559669772737848345984148653181341176726216553622238508296306498;
P=[2,17,19,48463,20650099,376018840263193489397987439236873583997122096511452343225772113000611087671413,315574902691581877528345013999136728634663121];
print("GRH-conditional unit discovery only; no class bound is claimed");
nf=nfinit([h,P]);
b=bnfinit(nf,1);
print("BNF returned; fu sentinel/count = ",b.fu==0,"/",#b.fu);
if(b.fu!=0,{
  for(i=1,#b.fu,{
    u=b.fu[i];
    print("candidate index =",i," string bytes =",#Str(u));
    if(#Str(u)<50000, print("candidate =",u));
    print("unit norm =",nfeltnorm(b.nf,u));
  });
});
quit;
