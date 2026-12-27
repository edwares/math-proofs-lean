// Second implementation. Input rows are projections of complete links onto
// the twelve outer vertices. A missing triple is stored by its three pairs.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <cassert>
using namespace std;
using Mask=unsigned short;
int pc(int u){return __builtin_popcount(u);}
#define BITS(i,u) for(int i=(u);i;i&=i-1)
int bit(int u){return __builtin_ctz(u);}
struct Link{
 Mask unseen[12][12];int floor[12];
 void read(FILE*f){
  for(int x=0;x<12;x++){
   floor[x]=0;
   for(int y=0;y<12;y++)unseen[x][y]=4095^(1<<x)^(1<<y);
  }
  for(int t=0;t<10;t++){
   int s;if(fscanf(f,"%d",&s)!=1||s<0||s>4095||(pc(s)!=4&&pc(s)!=5))exit(2);
   BITS(i,s){
    int x=bit(i);floor[x]++;
    BITS(j,s)unseen[x][bit(j)]&=~s;
   }
  }
 }
};
long long visited=0;
struct Problem{
 int k,active,need[12];Mask G[12][12];
 int minpair[12][12],total[12];
 bool component(int x,int singles,int spare){
  // Test all allowable sets of promoted vertices in a conflicting component.
  int left=singles;
  while(left){
   int cc=left&-left,nb=cc;
   for(;;){
    int old=cc;
    BITS(j,cc)nb|=G[x][bit(j)];
    cc=nb&singles;
    if(cc==old)break;
   }
   if(pc(nb)>5){
    if(spare==0)return false;
    BITS(j,cc)if(component(x,singles^(j&-j),spare-1))return true;
    return false;
   }
   left^=cc;
  }
  return true;
 }
 bool assign(int x,int d,int rest,int extra,int *rows){
  if(!rest){
   if(extra)return false;
   Problem p=*this;p.active^=1<<x;p.k-=d;
   for(int j=0;j<d;j++){
    int R=rows[j]|(1<<x);if(pc(R)!=6)abort();
    BITS(a,R){
     int u=bit(a);p.need[u]--;
     BITS(b,R)p.G[u][bit(b)]&=~R;
    }
   }
   return p.solve();
  }
  int y=-1,score=-1;
  BITS(j,rest){
   int v=bit(j),value=pc(G[x][v])+8*pc(G[x][v]&~rest);
   if(value>score)y=v,score=value;
  }
  int must=G[x][y]&~rest;
  for(int mask=0;mask<(1<<d);mask++){
   if(pc(mask)<minpair[x][y]||pc(mask)>minpair[x][y]+extra)continue;
   int seen=0;
   BITS(j,mask){
    int r=rows[bit(j)];if(pc(r)==5){seen=-1;break;}seen|=r;
   }
   if(seen<0||(must&~seen))continue;
   BITS(j,mask)rows[bit(j)]|=1<<y;
   if(assign(x,d,rest^(1<<y),extra+minpair[x][y]-pc(mask),rows))return true;
   BITS(j,mask)rows[bit(j)]^=1<<y;
  }
  return false;
 }
 bool solve(){
  ++visited;
  int sum=0;
  for(int x=0;x<12;x++){
   int q=0;
   for(int y=0;y<12;y++)if(y!=x){
    minpair[x][y]=(pc(G[x][y])+3)/4;q+=minpair[x][y];
   }
   total[x]=q;need[x]=max(need[x],(q+4)/5);
   if(need[x]>k||(!(active>>x&1)&&need[x]))return false;
   sum+=need[x];
  }
  if(!k)return true;
  if(sum>6*k||pc(active)<6)return false;
  BITS(i,active){
   int x=bit(i);
   if(need[x]>3)continue;
   int singles=0;
   BITS(j,active)if(x!=bit(j)&&minpair[x][bit(j)]==1)singles|=j&-j;
   if(!component(x,singles,5*need[x]-total[x])){
    need[x]++;if(++sum>6*k||need[x]>k)return false;
   }
  }
  while(sum<=6*k){
   int best=999,x=-1;
   BITS(i,active){
    int v=bit(i);
    if(need[v]<=3){
     int cost=5*need[v]-total[v];
     if(cost<=best)x=v,best=cost;
    }
   }
   if(x<0){fprintf(stderr,"Unhandled case\n");abort();}
   int rows[3]={};
   if(assign(x,need[x],active^(1<<x),best,rows))return true;
   if(++need[x]>k)return false;
   sum++;
  }
  return false;
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;
 FILE*f=fopen(argv[1],"r");if(!f)return 2;
 vector<Link> L[2];
 for(auto &a:L){
  int n;if(fscanf(f,"%d",&n)!=1||(n!=1026&&n!=4416))return 2;a.resize(n);
  for(auto &l:a)l.read(f);
 }
 char tail;if(fscanf(f," %c",&tail)!=EOF||ferror(f)||fclose(f))return 2;
 long long count=0;
 for(auto &a:L[1])for(auto &b:L[0]){
  Problem p{};p.k=7;p.active=4095;
  for(int x=0;x<12;x++){
   p.need[x]=11-a.floor[x]-b.floor[x];
   for(int y=0;y<12;y++)p.G[x][y]=a.unseen[x][y]&b.unseen[x][y];
   p.G[x][x]=0;
  }
  if(p.solve()){fprintf(stderr,"POSSIBLE %s\n",argv[1]);return 1;}
  count++;
 }
 printf("%s %lld %lld\n",argv[1],count,visited);
 return 0;
}
