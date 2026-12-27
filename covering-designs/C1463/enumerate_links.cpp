// Exact enumeration of local 5-row completions. Each node partitions
// extensions by the first available row covering a chosen uncovered pair.
// No MILP/SAT claims. Optional node limit produces INCOMPLETE, not UNSAT.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
struct Row{U cover; int mask;};
int h, N, E;
vector<Row> rows;
vector<vector<int>> covers;
vector<int> selected;
uint64_t nodes=0, solutions=0, limit=0;
bool stopped=false;
FILE* out=nullptr;
int pop(U x){return __builtin_popcountll(x);}
void dfs(U rem, const vector<int>& available, int k){
 if(stopped)return;
 ++nodes;
 if(limit && nodes>limit){stopped=true;return;}
 if(!k){
  if(!rem){solutions++;for(int i:selected)fprintf(out,"%d ",i);fputc('\n',out);}
  return;
 }
 if((int)available.size()<k)return;
 if(!rem){
  // Remaining redundant rows are still legal (exactly 5 rows).
  for(size_t j=0;j<available.size();j++){
   int i=available[j];selected.push_back(i);
   vector<int> tail(available.begin()+j+1,available.end());
   dfs(0,tail,k-1);selected.pop_back();
   if(stopped)return;
  }
  return;
 }
 int best[5]={0,0,0,0,0},freq[64]={};
 for(int i:available){
  U q=rem&rows[i].cover;int c=pop(q);
  if(c>best[k-1]){int j=k-1;while(j>0 && c>best[j-1]){best[j]=best[j-1];j--;}best[j]=c;}
  while(q){int b=__builtin_ctzll(q);freq[b]++;q&=q-1;}
 }
 int sum=0;for(int j=0;j<k;j++)sum+=best[j];if(sum<pop(rem))return;
 int edge=-1,minfreq=N+1;
 for(U q=rem;q;q&=q-1){int i=__builtin_ctzll(q);if(freq[i]<minfreq){minfreq=freq[i];edge=i;}}
 if(!minfreq)return;
 U bit=1ULL<<edge;
 if(k==1){
  for(int i:available)if((rows[i].cover&rem)==rem){solutions++;selected.push_back(i);for(int j:selected)fprintf(out,"%d ",j);fputc('\n',out);selected.pop_back();}
  return;
 }
 // Each extension has a uniquely least available row covering this edge.
 // Try all such rows, remove this and earlier edge-covering rows.
 vector<int> pool=available;
 for(int i:available)if(rows[i].cover&bit){
  pool.erase(find(pool.begin(),pool.end(),i));
  U next=rem&~rows[i].cover;
  if(pop(next)>10*(k-1))continue;
  selected.push_back(i);
  dfs(next,pool,k-1);
  selected.pop_back();
  if(stopped)return;
 }
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 FILE* f=fopen(argv[1],"r");
 out=fopen(argv[2],"w"); limit=strtoull(argv[3],nullptr,10);
 if(!f||!out||fscanf(f,"%d%d",&N,&E)!=2)return 2;
 for(int i=0;i<N;i++){unsigned long long x;int m; if(fscanf(f,"%llu%d",&x,&m)!=2)return 2;rows.push_back({(U)x,m});}
 vector<int> avail;for(int i=0;i<N;i++)avail.push_back(i);
 dfs((1ULL<<E)-1,avail,5);
 fclose(f);if(ferror(out)||fclose(out))return 2;
 printf("{\"nodes\":%llu,\"solutions\":%llu,\"complete\":%s}\n",(unsigned long long)nodes,(unsigned long long)solutions,stopped?"false":"true");
}
