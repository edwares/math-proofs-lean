// Each single-occurrence neighbor of x forces its entire closed
// neighborhood into its unique row. Adjacent singles share that row.
bool can(int *adj,int single,int budget){
 if(budget>=pop(single))return true;
 int todo=single;
 while(todo){
  int seed=todo&-todo,group=seed,used=0,closure=0;
  while(group&~used){
   int y=__builtin_ctz(group&~used); used|=1<<y;closure|=adj[y];group|=adj[y]&single;
   if(pop(closure)>5){
    if(!budget)return false;
    for(int t=used;t;t&=t-1)if(can(adj,single^(t&-t),budget-1))return true;
    return false;
   }
  }
  todo&=~group;
 }
 return true;
}
bool possible(array<U,4> rem,int *lb,int *L,int *pd,int sum){
 for(int x=0;x<12;x++)if(lb[x]<=3){
  int adj[12]={},single=0;
  for(int y=0;y<12;y++)if(y!=x&&L[idx[x][y]]==1){
   single|=1<<y;adj[y]=1<<y;
   for(int z=0;z<12;z++)if(z!=x&&z!=y){
    int t=tid[x][y][z];if((rem[t/64]>>(t%64))&1)adj[y]|=1<<z;
   }
  }
  if(!can(adj,single,5*lb[x]-pd[x])&&++sum>42)return false;
 }
 return true;
}
