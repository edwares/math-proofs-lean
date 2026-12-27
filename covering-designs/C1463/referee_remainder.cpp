#include <array>
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <random>
#include <cassert>
using namespace std;
const int N=924, P=66, T=220;
using Trip=bitset<T>; using Pool=bitset<N>;
int pc(int m){return __builtin_popcount((unsigned)m);}
int E[P][2], H[T][3];
int masks[N]; Trip covers[N], bypt[12], bypair[P]; Pool contains[12], containsPair[P], containsTrip[T];
int ep[12][12]; 
void init(){
 int p=0,t=0,n=0;
 for(int x=0;x<12;x++)for(int y=x+1;y<12;y++){E[p][0]=x;E[p][1]=y;ep[x][y]=ep[y][x]=p++;}
 for(int x=0;x<12;x++)for(int y=x+1;y<12;y++)for(int z=y+1;z<12;z++){H[t][0]=x;H[t][1]=y;H[t][2]=z;for(int i:{x,y,z})bypt[i].set(t);for(int e:{ep[x][y],ep[x][z],ep[y][z]})bypair[e].set(t);t++;}
 for(int m=0;m<4096;m++)if(pc(m)==6){
   masks[n]=m;
   for(int x=0;x<12;x++)if(m>>x&1)contains[x].set(n);
   for(int e=0;e<P;e++)if((m>>E[e][0]&1)&&(m>>E[e][1]&1))containsPair[e].set(n);
   for(int t=0;t<T;t++)if((m>>H[t][0]&1)&&(m>>H[t][1]&1)&&(m>>H[t][2]&1)){covers[n].set(t);containsTrip[t].set(n);}
   n++;
 }
 assert(n==N&&p==P&&t==T);
}
struct State{int k,pt[12],pair[P];Trip rem;Pool pool;};
uint64_t nodes=0, limit=0;
bool search(State s){
 if(++nodes==limit)throw 1;
 int q[12]{},L[P],low[12],ub[12],pos[12]{},total=0;
 for(int e=0;e<P;e++){
  L[e]=max({0,s.pair[e],int((s.rem&bypair[e]).count()+3)/4});
  if(L[e]>s.k)return false;
  if(L[e]==s.k&&s.k)s.pool&=containsPair[e];
  int x=E[e][0],y=E[e][1];q[x]+=L[e];q[y]+=L[e];
  if(L[e]){pos[x]|=1<<y;pos[y]|=1<<x;}
 }
 for(int x=0;x<12;x++){
  low[x]=max({0,s.pt[x],(q[x]+4)/5,int((s.rem&bypt[x]).count()+9)/10});
  if(low[x]>s.k)return false;
  total+=low[x];
 }
 if(total>6*s.k)return false;
 if(!s.k)return s.rem.none();
 if(s.pool.count()<(size_t)s.k)return false;
 const int slack=6*s.k-total;
 for(int x=0;x<12;x++){
  ub[x]=min(s.k,low[x]+slack);
  if(!ub[x])s.pool&=~contains[x];
  if(low[x]==s.k)s.pool&=contains[x];
 }
 // A candidate block uses one degree slot at its six points. Each pair
 // minimum in that block drops by at most one. If remaining point slots
 // could no longer cover the pair-degree demand, the candidate is impossible.
 for(size_t i=s.pool._Find_first();i<N;i=s.pool._Find_next(i)){
   int m=masks[i];bool bad=false;
   for(int x=0;x<12;x++)if(m>>x&1){
    if(q[x]-pc(m&pos[x])>5*(ub[x]-1)){bad=true;break;}
    if(int((s.rem&bypt[x]&~covers[i]).count())>10*(ub[x]-1)){bad=true;break;}
   }
   if(bad)s.pool.reset(i);
 }
 if(s.pool.count()<(size_t)s.k)return false;
 Pool pivot=s.pool;size_t best=s.pool.count();
 auto choose=[&](Pool const& p,int demand){
  Pool v=s.pool&p;size_t n=v.count();
  if(n<(size_t)demand){pivot.reset();best=0;return;}
  if(n<best){best=n;pivot=v;}
 };
 for(int x=0;x<12;x++)if(low[x])choose(contains[x],low[x]);
 for(int e=0;e<P;e++)if(L[e])choose(containsPair[e],L[e]);
 for(size_t t=s.rem._Find_first();t<T;t=s.rem._Find_next(t))choose(containsTrip[t],1);
 if(!best)return false;
 // Partition distinct completions by the first remaining block satisfying
 // the chosen positive obligation. No active-point elimination or row labels.
 for(size_t i=pivot._Find_first();i<N;i=pivot._Find_next(i)){
   s.pool.reset(i);State c=s;c.k--;c.rem&=~covers[i];int m=masks[i];
   for(int x=0;x<12;x++)if(m>>x&1)c.pt[x]--;
   for(int e=0;e<P;e++)if((m>>E[e][0]&1)&&(m>>E[e][1]&1))c.pair[e]--;
   if(search(c))return true;
 }
 return false;
}
struct Feature {array<unsigned char,12> pt;array<unsigned char,P> pair;Trip cov;};
Feature readfeature(ifstream &f){
 Feature a;array<unsigned char,32> b;f.read((char*)a.pt.data(),12);f.read((char*)a.pair.data(),P);f.read((char*)b.data(),32);if(!f)exit(2);
 for(int t=0;t<T;t++)if(b[t/8]>>(t%8)&1)a.cov.set(t);
 return a;
}
int main(int argc,char**argv){
 init();
 if(argc!=3&&argc!=4)return 2;
 ifstream f(argv[1],ios::binary), records(argv[2],ios::binary);if(!f||!records)return 2;
 uint32_t n,m,raw;array<unsigned char,P> share;
 f.read((char*)&n,4);f.read((char*)&m,4);f.read((char*)share.data(),P);
 if(!f||(n!=1026&&n!=4416)||(m!=1026&&m!=4416))return 2; vector<Feature> A,B;for(unsigned i=0;i<n;i++)A.push_back(readfeature(f));for(unsigned i=0;i<m;i++)B.push_back(readfeature(f));
 int checked=0,unknown=0;int step=argc==4?stoi(argv[3]):1;int i=0;
 while(records.read((char*)&raw,4)){
   if((i++%step)!=0)continue;
   auto &a=A.at(raw>>16),&b=B.at(raw&65535);
   State s{};s.k=7;s.rem=~(a.cov|b.cov);s.pool.set();
   for(int x=0;x<12;x++)s.pt[x]=11-a.pt[x]-b.pt[x];
   for(int e=0;e<P;e++)s.pair[e]=3+share[e]-a.pair[e]-b.pair[e];
   limit=nodes+100000;
   try{if(search(s)){cerr<<"POSSIBLE "<<raw<<endl;return 3;}checked++;}
   catch(int){unknown++;}
 }
 if(records.bad()||records.gcount()||unknown)return 2; cout<<argv[2]<<" checked="<<checked<<" unresolved="<<unknown<<" nodes="<<nodes<<endl;
}
