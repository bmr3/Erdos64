#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv) {
int t=30; int u=19; double eps=exp2(-u); int wo=19;
const int N=2048;
double c[N+1],r[2*N+1],z[N+1]={},pre[2*N+1],h[2*N+1]={};for(int k=0;k<=2*N;k++)pre[k]=1;
for(int i=0;i<=N;i++)c[i]=exp2(-.5*min(i,t/2));double E0=t>=2?.5:.75;
for(int i=2;i<=N;i++)z[i]=1;
for(int n=0;n<1150;n++){
 for(int k=1;k<=2*N;k++){
 double b=pre[k];if(k<17)b=0;else if(k<=32) b=min(b,k%2==0?(k==32?eps/2:eps):(k<=29?eps:(wo==0?(exp2(-15)+eps):exp2(-wo))));
 else for(int j=max(0,k-1-N);j<=(k-1)/2;j++)b=min(b,c[j]*c[k-1-j]);
 if(k>=64&&k<=2048&&(k&(k-1))==0){
 double s=0;for(int q=17;q<=k-17;q++)s+=q*r[k-q]*r[q];
 b=min(b,.5*r[k-2]+s);
 int a=k/2;double A=exp2(2-a)*E0+.5*s;if(a==32){double w=0,pow=1;for(int j=a-3;j>=0;j-=2){w+=pow*c[j];pow*=.5;r[k-2]=min(r[k-2],pow*r[a+j-1]+sqrt(A)*w);}} b=min(b,.5*r[k-2]+s);
 }
 r[k]=b;
 }


 pre[2*N]=r[2*N]; for(int step=0;step<6;step++){
 for(int m=N-1;m>=17;m--){
 double u=r[2*m];
 int last=min({m-2,N-m,128});
 for(int j=1;j<=last;j+=j<8?1:j/4){
 int y=m-j;
 if(2*y+4*j<=t)continue;
 double a=min(pre[2*m-2*j],r[2*m-2*j]),b=pre[2*m+2*j];
 if(4*j+4<=t){
 double ep=exp2(2-y)*max(0,y+2*j-t/2);
 u=min(u,sqrt((a+ep)*(b+ep*(exp2(-2*j)+3*eps)))+(j==1?ep*.25:0)+exp2(15-2*j-y)*eps);
 }else{
 double ep=exp2(2-y)*(6*y);
 u=min(u,sqrt((a+ep)*(b+ep*c[2*j]*c[2*j])));
 }
 }
 pre[2*m]=min(pre[2*m],u);
 }
 } double err=0;
 for(int i=1;i<=N;i++){
 double x=sqrt(.5*(c[i-1]*c[i-1]+r[2*i]));

  int p=t/2+(t==30);
  for(int l=1;l<=min(i-1,p/2);l++){
   int q=2*i-1-p;
   if(q<0||q>N)continue;
   x=min(x,sqrt(exp2(-l-1)*c[i-l-1]*c[i-l-1]+.5*sqrt((l+1)*exp2(-p)+(l==1?3.25:l==2?5:8)*eps)*c[q]));
  }
 err=max(err,abs(x/c[i]-1));c[i]=x;
 }
 if(n>40 &&err<1e-12){cerr<<n<<endl;break;}
}
for(int i=1;i<=N;i++){cout<<i<<" "<<setprecision(17)<<c[i]<<" "<<r[2*i]<<" "<<z[i]<<" "<<r[2*i-1]<<endl;}
cout<<t<<" ";for(int i:{8,16,20,24,32,40,64,128,256,512})cout<<setprecision(3)<<c[i]<<" ";
double l=0,w=0;for(int i=1;i<=2*N;i++)l+=80*i*r[i]*pow(.9924,1-i),w+=80*i*r[i]*pow(.99895,1-i);cout<<l<<" "<<w<<endl;
}
