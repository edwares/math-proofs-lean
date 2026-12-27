// Necessary completion tests for pairs of exact local links.
// Input consists of the two lists of local features, shared-pair counts.
// For each candidate remove covered outer triples; seven outside 6-sets
// must cover all remaining triples. Count lower bounds on outside degrees.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <iostream>
using namespace std;using U=uint64_t;
struct Feature{unsigned char deg[12],pair[66];array<U,4> bits;};
array<U,4> ptmask[12]{},pmask[66]{},full{};
int endpoints[66][2];
int pop(U x){return __builtin_popcountll(x);}
int masked(const array<U,4>& a,const array<U,4>& b){int n=0;for(int t=0;t<4;t++)n+=pop(a[t]&b[t]);return n;}
int tid[12][12][12],idx[12][12];
#include "finish.hpp"
int main(int argc,char**argv){
 if(argc!=4)return 2;int extra=-1;FILE*f=fopen(argv[1],"rb");if(!f)return 2;
 unsigned n1,n2;unsigned char share[66];
 if(fread(&n1,4,1,f)!=1||fread(&n2,4,1,f)!=1||fread(share,1,66,f)!=66)return 2;
 if((n1!=1026&&n1!=4416)||(n2!=1026&&n2!=4416))return 2; vector<Feature> ls[2];ls[0].resize(n1);ls[1].resize(n2);
 for(auto& L:ls)for(auto& a:L){
  if(fread(a.deg,1,12,f)!=12||fread(a.pair,1,66,f)!=66||fread(a.bits.data(),8,4,f)!=4)return 2;
 }
 if(fgetc(f)!=EOF||ferror(f))return 2;fclose(f);
 int id[12][12]={},p=0,t=0;
 for(int i=0;i<12;i++)for(int j=i+1;j<12;j++){id[i][j]=id[j][i]=p;endpoints[p][0]=i;endpoints[p][1]=j;p++;}
 for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)for(int k=j+1;k<12;k++,t++){
  tid[i][j][k]=tid[i][k][j]=tid[j][i][k]=tid[j][k][i]=tid[k][i][j]=tid[k][j][i]=t;U v=1ULL<<(t%64);int w=t/64;full[w]|=v;ptmask[i][w]|=v;ptmask[j][w]|=v;ptmask[k][w]|=v;
  pmask[id[i][j]][w]|=v;pmask[id[i][k]][w]|=v;pmask[id[j][k]][w]|=v;
 }
 for(int a=0;a<12;a++)for(int b=0;b<12;b++)idx[a][b]=id[a][b]; FILE*record=fopen(argv[2],"wb");if(!record)return 2;uint64_t reject1=0,reject2=0,survive=0;int exi=-1,exj=-1;
 // Optional output of compatible pair indices is deliberately not needed:
 // replay reproduces deterministic counts and first positive control.
 FILE* input=fopen(argv[3],"rb");if(!input)return 2;unsigned raw;uint64_t num=0;
 while(true){auto nr=fread(&raw,1,4,input);if(!nr)break;if(nr!=4)return 2;num++;
  unsigned i=raw>>16,j=raw&65535;if(i>=n1||j>=n2)return 2;
  const auto&a=ls[0][i];const auto&b=ls[1][j];
  array<U,4> rem;for(int k=0;k<4;k++)rem[k]=full[k]&~(a.bits[k]|b.bits[k]);
  int lb[12],sum=0;
  for(int x=0;x<12;x++){
   int root=a.deg[x]+b.deg[x]-1;
   // 10 triples through x in an outside 6-set.
   lb[x]=max({0,10+(x==extra)-root,(masked(rem,ptmask[x])+9)/10});sum+=lb[x];
  }
  if(sum>42||*max_element(lb,lb+12)>7){reject1++;continue;}
  int pairdeg[12]={},L[66];
  for(int k=0;k<66;k++){
   // Each outside block through x,y covers 4 remaining outer triples.
   // Also enforce pair multiplicity >=3 globally.
   int low=max({0,3-(a.pair[k]+b.pair[k]-share[k]),(masked(rem,pmask[k])+3)/4});
   L[k]=low;pairdeg[endpoints[k][0]]+=low;pairdeg[endpoints[k][1]]+=low;
  }
  for(int x=0;x<12;x++)lb[x]=max(lb[x],(pairdeg[x]+4)/5);
  sum=0;for(int x:lb)sum+=x;
  if(sum>42||*max_element(lb,lb+12)>7){reject2++;continue;}
  if(!possible(rem,lb,L,pairdeg,sum))continue;
  survive++;unsigned code=(i<<16)|j;if(fwrite(&code,4,1,record)!=1)return 2;
 }
 if(ferror(input)||fclose(input))return 2;if(ferror(record)||fclose(record))return 2;fprintf(stderr,"%s %lld %lld\n",argv[1],calls,leaves);printf("%s %llu %llu\n",argv[1],(unsigned long long)(num),(unsigned long long)survive);
}
