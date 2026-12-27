#define main verify_driver
#include "verify.cpp"
#undef main
#include <random>
int main(){
 std::mt19937 rng(104729);
 int a[12];for(int i=0;i<12;i++)a[i]=i;
 for(int run=0;run<200;run++){
  Problem p{};p.k=7;p.active=4095;
  for(int j=0;j<7;j++){
   if(j%2==0)shuffle(a,a+12,rng);
   int R=0;for(int l=0;l<6;l++)R|=1<<a[l+6*(j%2)];
   BITS(i,R){
    int x=bit(i);p.need[x]++;
    BITS(t,R^(1<<x)){
     int y=bit(t);p.G[x][y]|=R^(1<<x)^(1<<y);
    }
   }
  }
  if(!p.solve())return 1;
 }
 Problem q{};q.k=1;q.active=4095;
 for(int i=0;i<7;i++)q.need[i]=1;
 if(q.solve())return 1;
 printf("200 feasible seven-block tests and one impossible capacity test passed.\n");
}
