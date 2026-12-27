// Independent exhaustive enumerator: increasing exclusion by the first
// uncovered pair, with only union and crude capacity pruning. Sorted
// results must match enumerate_links.cpp exactly, not just in count.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
vector<U> masks;vector<int> chosen;FILE*out;unsigned long long nodes=0,solutions=0;
int pop(U x){return __builtin_popcountll(x);}
void go(U need,const vector<int>& pool,int k){
 ++nodes;
 if(k==0){if(!need){auto c=chosen;sort(c.begin(),c.end());for(int i:c)fprintf(out,"%d ",i);fputc('\n',out);solutions++;}return;}
 if((int)pool.size()<k||pop(need)>10*k)return;
 if(k==1){for(int i:pool)if((need&masks[i])==need){chosen.push_back(i);go(0,{},0);chosen.pop_back();}return;}
 U possible=0;int mx=0;for(int i:pool){U c=masks[i]&need;possible|=c;mx=max(mx,pop(c));}
 if(possible!=need||pop(need)>mx*k)return;
 U pivot=need&-need;
 // With no uncovered pairs, take the increasing first row of extension.
 // Otherwise partition by least index in the extension covering pivot.
 for(size_t j=0;j<pool.size();j++){
  int i=pool[j];if(need&&!(masks[i]&pivot))continue;
  vector<int> next;next.reserve(pool.size());
  for(size_t l=0;l<pool.size();l++)if(l!=j&&(l>j||(need&&!(masks[pool[l]]&pivot))))next.push_back(pool[l]);
  if(pop(need&~masks[i])>10*(k-1))continue;
  chosen.push_back(i);go(need&~masks[i],next,k-1);chosen.pop_back();
 }
}
int main(int argc,char**argv){
 if(argc!=3)return 2;FILE*f=fopen(argv[1],"r");out=fopen(argv[2],"w");int N,E;if(!f||!out||fscanf(f,"%d%d",&N,&E)!=2)return 2;
 vector<int> pool;for(int i=0;i<N;i++){unsigned long long m;int unused;if(fscanf(f,"%llu%d",&m,&unused)!=2)return 2;masks.push_back(m);pool.push_back(i);}
 go((1ULL<<E)-1,pool,5);fclose(f);if(ferror(out)||fclose(out))return 2;
 printf("{\"nodes\":%llu,\"solutions\":%llu,\"complete\":true}\n",nodes,solutions);
}
