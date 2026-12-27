long long calls=0,leaves=0;
struct State{
 array<U,4> rem;
 int active,k,pt[12],pairmin[66];
 bool search();
};
int answer[7];
struct Local{
 State *base;
 bool extend(){
  leaves++;
  State child=*base;child.active^=1<<x;child.k-=d;
  for(int r=0;r<d;r++){
   int row=1<<x;
   for(int y=0;y<12;y++)if(y!=x&&(m[y]>>r&1))row|=1<<y;
   if(pop(row)!=6 || (row&~base->active))abort();
   for(int l=0;l<r;l++)if(answer[child.k+l]==row)return false;
   answer[child.k+r]=row;
   for(int a=row;a;a&=a-1){
    int i=__builtin_ctz(a);child.pt[i]--;
    for(int b=a&(a-1);b;b&=b-1){
     int j=__builtin_ctz(b);child.pairmin[idx[i][j]]--;
     for(int c=b&(b-1);c;c&=c-1){
      int t=tid[i][j][__builtin_ctz(c)];child.rem[t/64]&=~(1ULL<<(t%64));
     }
    }
   }
  }
  return child.search();
 }
 int nb[12],order[12],m[12],minimum[12],cap[7],d,n,x;
 bool dfs(int pos,int left,int sym){
  if(pos==n)return left==0&&extend();
  int y=order[pos],allowed=0,required=0; if(!(base->active>>y&1))return minimum[y]==0&&dfs(pos+1,left,sym);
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
    if(c<base->pt[y]-(base->k-d)||pop(a)!=c||(a&~allowed)||(required&~a)||((a>>1)&sym&~a))continue;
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

bool State::search(){
 ++calls;
 int n=pop(active);
 if(k==0){for(int v:pt)if(v>0)return false;for(int v:pairmin)if(v>0)return false;return !(rem[0]|rem[1]|rem[2]|rem[3]);}
 if(n<6||(n==6&&k>1))return false;
 int L[66],pd[12]={},sum=0;
 for(int e=0;e<66;e++){
  int a=endpoints[e][0],b=endpoints[e][1];
  L[e]=max(pairmin[e],(masked(rem,pmask[e])+3)/4);
  pd[a]+=L[e];pd[b]+=L[e];
 }
 for(int i=0;i<12;i++){
  pt[i]=max({pt[i],(pd[i]+4)/5,(masked(rem,ptmask[i])+9)/10});
  if(pt[i]>k||(!(active>>i&1)&&pt[i]))return false;
  sum+=pt[i];
 }
 while(sum<=6*k){
  int x=-1,best=10000;
  for(int i=0;i<12;i++)if((active>>i&1)&&pt[i]<=3){
   int cost=10*(5*pt[i]-pd[i])+pt[i];
   if(cost<best)x=i,best=cost;
  }
  if(x<0)abort();
  if(pt[x]==0){
   State child=*this;child.active^=1<<x;
   if(child.search())return true;
  }else{
   Local s;s.base=this;
   if(s.test(x,pt[x],rem,L,pd[x]))return true;
  }
  pt[x]++;sum++;if(pt[x]>k)return false;
 }
 return false;
}
bool possible(array<U,4> rem,int *lb,int *L,int *pd,int sum){
 State st;st.active=4095;st.k=7;st.rem=rem;
 copy(lb,lb+12,st.pt);copy(L,L+66,st.pairmin);
 if(!st.search())return false;
 for(int i:answer)fprintf(stderr,"%d ",i);
 fprintf(stderr,"FOUND\n");return true;
}
