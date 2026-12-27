#include <array>
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std; using U=uint64_t;
int main(){
 for(int h=0;h<=2;h++){
  int B=0,C=0,X=0,U0=0; for(int i=3;i<6;i++)X|=1<<i;
  for(int i=6;i<10;i++)B|=1<<i;
  for(int i=10;i<14;i++)C|=1<<i;
  for(int i=0;i<h;i++)U0|=1<<(6+i);
  for(int i=0;i<4-h;i++)U0|=1<<(10+i);
  vector<int> fixed={(1<<1)|(1<<2)|X,(1<<1)|B,(1<<1)|C,(1<<2)|U0,(1<<2)|((B|C)^U0)};
  vector<int> edges;
  for(int i=1;i<14;i++)for(int j=i+1;j<14;j++){
   int e=(1<<i)|(1<<j); if(none_of(fixed.begin(),fixed.end(),[&](int p){return (p&e)==e;}))edges.push_back(e);
  }
  vector<int> rows;
  for(int a=3;a<14;a++)for(int b=a+1;b<14;b++)for(int c=b+1;c<14;c++)for(int d=c+1;d<14;d++)for(int e=d+1;e<14;e++)rows.push_back((1<<a)|(1<<b)|(1<<c)|(1<<d)|(1<<e));
  vector<U> cov; vector<vector<int>> post(edges.size()); vector<bitset<462>> inv(edges.size());
  for(int i=0;i<462;i++){U m=0;for(int j=0;j<(int)edges.size();j++)if((rows[i]&edges[j])==edges[j]){m|=U(1)<<j;post[j].push_back(i);inv[j].set(i);}cov.push_back(m);}
  U full=(U(1)<<edges.size())-1;
  set<array<int,5>> solutions; long long checks=0;
  // Unlike the submitted recursive enumerators, choose the first three in
  // their fixed numerical order, then solve the last two by bitset intersection.
  for(int i=0;i<460;i++)for(int j=i+1;j<461;j++){
   U u=full&~(cov[i]|cov[j]);
   if(__builtin_popcountll(u)>30)continue;
   for(int k=j+1;k<462;k++){
    U v=u&~cov[k];
    if(__builtin_popcountll(v)>20)continue;
    if(!v){for(int a=k+1;a<462;a++)for(int b=a+1;b<462;b++)solutions.insert({i,j,k,a,b});continue;}
    int pivot=__builtin_ctzll(v);
    // Either of the two remaining rows may cover pivot. Both must exceed k.
    for(int a:post[pivot])if(a>k){
     U w=v&~cov[a]; if(__builtin_popcountll(w)>10)continue;checks++;
     bitset<462> pool;pool.set();
     while(w){int e=__builtin_ctzll(w);pool&=inv[e];w&=w-1;}
     for(int b=k+1;b<462;b++)if(b!=a&&pool.test(b))solutions.insert({i,j,k,min(a,b),max(a,b)});
    }
   }
  }
  cout<<h<<" edges="<<edges.size()<<" count="<<solutions.size()<<" intersections="<<checks<<endl;
  FILE* f=fopen((string("referee_local_")+to_string(h)+".txt").c_str(),"w");
  if(!f)return 2;for(auto s:solutions){for(auto a:s)fprintf(f,"%d ",a);fprintf(f,"\n");}if(ferror(f)||fclose(f))return 2;
 }
}
