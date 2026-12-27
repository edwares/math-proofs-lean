#define main supplied_main
#include "verify.cpp"
#undef main
#include <bitset>
#include <array>
#include <random>
#include <iostream>
using TS=bitset<220>;
struct Row{int m;TS t;};
vector<Row> pool;
int ep[220][3];
TS triples(int m){TS u;for(int j=0;j<220;j++)if((m>>ep[j][0]&1)&&(m>>ep[j][1]&1)&&(m>>ep[j][2]&1))u.set(j);return u;}
bool brute(int k,int i,TS rem,array<int,12> need){
 if(!k){if(rem.any())return false;for(int z:need)if(z>0)return false;return true;}
 for(int j=i;j<(int)pool.size();j++){auto t=need;for(int z=0;z<12;z++)if(pool[j].m>>z&1)t[z]--;if(brute(k-1,j,rem&~pool[j].t,t))return true;}
 return false;
}
int main(){
 int j=0;for(int a=0;a<12;a++)for(int b=a+1;b<12;b++)for(int c=b+1;c<12;c++){ep[j][0]=a;ep[j][1]=b;ep[j][2]=c;j++;}
 mt19937 rng(415641);int yes=0,no=0;
 for(int it=0;it<6000;it++){
  int n=6+rng()%3,k=rng()%4,active=0;vector<int> points(12);for(int x=0;x<12;x++)points[x]=x;shuffle(points.begin(),points.end(),rng);
  for(int x=0;x<n;x++)active|=1<<points[x];
  pool.clear();for(int m=0;m<4096;m++)if((m&active)==m&&pc(m)==6)pool.push_back({m,triples(m)});
  TS rem;array<int,12> need{};
  for(int z=0;z<k;z++){auto r=pool[rng()%pool.size()];rem|=r.t;for(int x=0;x<12;x++)if(r.m>>x&1)need[x]++;}
  for(int t=0;t<220;t++)if(rem[t]&&rng()%3==0)rem.reset(t);
  for(int x=0;x<12;x++)if(rng()%3==0)need[x]--;
  // Half the cases alter obligations, producing a mix of feasible and
  // infeasible instances without relying on planted labels for the answer.
  if(it%2){for(int z=0;z<1+(int)(rng()%3);z++)need[points[rng()%n]]++;if(rng()%2&&n>=3){int t;do{t=rng()%220;}while(!(active>>ep[t][0]&1)||!(active>>ep[t][1]&1)||!(active>>ep[t][2]&1));rem.set(t);}}
  bool b=brute(k,0,rem,need);
  Problem p{};p.k=k;p.active=active;copy(need.begin(),need.end(),p.need);
  for(int t=0;t<220;t++)if(rem[t])for(int x:ep[t])for(int y:ep[t])if(x!=y){int z=ep[t][0]^ep[t][1]^ep[t][2]^x^y;p.G[x][y]|=1<<z;}
  bool v=p.solve();
  if(v!=b){cerr<<"MISMATCH "<<it<<" "<<b<<" "<<v<<endl;return 3;}
  yes+=b;no+=!b;
 }
 cout<<"6000 randomized exact comparisons; feasible="<<yes<<" infeasible="<<no<<"; no mismatches"<<endl;
}
