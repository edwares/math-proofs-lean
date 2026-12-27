struct Local{
 int nb[12],order[12],m[12],minimum[12],cap[7],d,n,x;
 bool dfs(int pos,int left,int sym){
  if(pos==n)return left==0;
  int y=order[pos],allowed=0,required=0;
  for(int k=0;k<d;k++){
   if(cap[k])allowed|=1<<k;
   if(cap[k]==n-pos)required|=1<<k;
  }
  int links=0;
  for(int z=nb[y];z;z&=z-1){
   int u=__builtin_ctz(z);
   if(m[u]>0){links|=1<<m[u];if(pop(m[u])==1)required|=m[u];}
  }
  if(required&~allowed)return false;
  for(int c=minimum[y];c<=min(d,minimum[y]+left);c++){
   for(int a=0;a<(1<<d);a++){
    if(pop(a)!=c||(a&~allowed)||(required&~a)||((a>>1)&sym&~a))continue;
    bool ok=true;
    for(int t=links;t;t&=t-1)if(!(a&__builtin_ctz(t))){ok=false;break;}
    if(!ok)continue;
    m[y]=a;
    for(int t=a;t;t&=t-1)cap[__builtin_ctz(t)]--;
    if(dfs(pos+1,left-c+minimum[y],sym&~(a^(a>>1))))return true;
    for(int t=a;t;t&=t-1)cap[__builtin_ctz(t)]++;
    m[y]=0;
   }
  }
  return false;
 }
 bool test(int v,int degree,array<U,4> rem,int*L,int pd){
  x=v;d=degree;n=0;int todo=4095^(1<<x);
  for(int y=0;y<12;y++)if(y!=x){
   m[y]=0;nb[y]=0;minimum[y]=L[idx[x][y]];
   for(int z=0;z<12;z++)if(z!=x&&z!=y){
    int t=tid[x][y][z];if(rem[t/64]>>(t%64)&1)nb[y]|=1<<z;
   }
  }
  while(todo){
   int best=-1,score=-999;
   for(int t=todo;t;t&=t-1){
    int y=__builtin_ctz(t),s=pop(nb[y])+6*pop(nb[y]&~todo)+3*(minimum[y]==1);
    if(s>score)best=y,score=s;
   }
   order[n++]=best;todo^=1<<best;
  }
  fill(cap,cap+d,5);return dfs(0,5*d-pd,(1<<(d-1))-1);
 }
};
bool possible(array<U,4> rem,int *lb,int *L,int *pd,int sum){
 Local s;
 for(int x=0;x<12;x++)if(lb[x]>0&&lb[x]<=3){
  if(!s.test(x,lb[x],rem,L,pd[x])&&++sum>42)return false;
 }
 return true;
}
