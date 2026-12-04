/* Exact GF(2) rank and right-kernel certificate using installed M4RI 1.0.0.
 * The M4RI echelon form is used only to construct a full-rank/kernel result.
 * Every reported kernel vector is re-read against every original CSR row.
 */
#include <m4ri/m4ri.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <limits.h>

static double now(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
  return t.tv_sec + 1e-9*t.tv_nsec;
}
static mzd_t *load_csr(const char *path, int *nr_out, int *nc_out, int with_header) {
  FILE *f=fopen(path,"r");
  if(!f){perror(path);exit(2);}
  char *line=NULL; size_t cap=0; ssize_t z; int nr=0,nc=0,row=0;
  z=getline(&line,&cap,f);
  if(z<0 || sscanf(line,"# rows %d columns %d",&nr,&nc)!=2 || nr<0 || nc<0){
    fprintf(stderr,"bad CSR header\n");exit(2);
  }
  mzd_t *A=mzd_init(nr,nc);
  if(!A){fprintf(stderr,"mzd_init failed\n");exit(2);}
  while((z=getline(&line,&cap,f))>=0){
    if(row>=nr){fprintf(stderr,"too many rows\n");exit(2);}
    int last=-1;
    for(char *s=line,*end;;s=end){
      long c=strtol(s,&end,10);
      if(end==s)break;
      errno=0;
      if(c<0 || c>=nc){fprintf(stderr,"bad column %ld in row %d\n",c,row);exit(2);}
      if(c<=last){fprintf(stderr,"unsorted/duplicate column in row %d\n",row);exit(2);}
      if(!mzd_read_bit(A,row,c))mzd_write_bit(A,row,c,1);
      last=c;
    }
    ++row;
  }
  free(line);
  if(ferror(f) || row!=nr){fprintf(stderr,"bad CSR row count %d != %d\n",row,nr);exit(2);}
  fclose(f);*nr_out=nr;*nc_out=nc;(void)with_header;return A;
}
static int first_one(mzd_t *A,int r,int start,int nc) {
  word const *row=mzd_row_const(A,r);
  int wid=nc>0?(nc-1)/m4ri_radix:0;
  for(int w=start/m4ri_radix;w<=wid;w++){
    word x=row[w];
    if(w==start/m4ri_radix && start%m4ri_radix)
      x &= ~((word)0) << (start%m4ri_radix);
    if(x)return w*m4ri_radix+__builtin_ctzll((unsigned long long)x);
  }
  return -1;
}
static void verify_kernel(const char *path,mzd_t *A,int nr,int nc,const int *pivots) {
  int rank=nr;
  (void)rank;
  int np=0; for(int r=0;pivots && pivots[r]>=0;r++)np++;
  int *isfree=calloc(nc,sizeof(int));int *freecol=malloc((nc-np)*sizeof(int));
  if(!isfree||!freecol){fprintf(stderr,"allocation failed\n");exit(2);}
  for(int j=0;j<nc;j++)isfree[j]=1;
  for(int r=0;r<np;r++)isfree[pivots[r]]=0;
  int nf=0;for(int j=0;j<nc;j++)if(isfree[j])freecol[nf++]=j;
  int nw=nc>m4ri_radix?(nc-1)/m4ri_radix+1:1;
  word *x=calloc(nw,sizeof(word));
  if(!x){fprintf(stderr,"kernel allocation failed\n");exit(2);}
  char outpath[4096];
  if(snprintf(outpath,sizeof(outpath),"%s.kernel.txt",path)>=(int)sizeof(outpath))exit(2);
  FILE *out=fopen(outpath,"w");if(!out){perror(outpath);exit(2);}
  fprintf(out,"# rows %d columns %d rank %d nullity %d\n",nr,nc,np,nf);
  for(int k=0;k<nf;k++){
    memset(x,0,nw*sizeof(word));
    int f=freecol[k];x[f/m4ri_radix]|=(word)1<<(f%m4ri_radix);
    for(int r=np-1;r>=0;r--){
      unsigned par=0;word const *row=mzd_row_const(A,r);
      for(int w=0;w<nw;w++)par^=__builtin_parityll((unsigned long long)(row[w]&x[w]));
      if(par)x[pivots[r]/m4ri_radix]|=(word)1<<(pivots[r]%m4ri_radix);
    }
    FILE *in=fopen(path,"r");if(!in){perror(path);exit(2);}
    char *line=NULL;size_t cap=0;ssize_t z=getline(&line,&cap,in);int rowno=0;
    if(z<0)exit(2);
    while((z=getline(&line,&cap,in))>=0){
      unsigned par=0;
      for(char *s=line,*end;;s=end){long c=strtol(s,&end,10);if(end==s)break;
        if(c<0||c>=nc)exit(2);
        par^=(x[c/m4ri_radix]>>(c%m4ri_radix))&1;
      }
      if(par){fprintf(stderr,"KERNEL_CHECK_FAIL vector %d row %d\n",k,rowno);exit(3);}
      rowno++;
    }
    free(line);fclose(in);
    if(rowno!=nr){fprintf(stderr,"wrong original row count\n");exit(2);}
    int nnz=0;
    fprintf(out,"VECTOR %d FREE %d VERIFIED_ROWS %d\n",k,f,nr);
    for(int c=0;c<nc;c++)if((x[c/m4ri_radix]>>(c%m4ri_radix))&1){
      fprintf(out,"%d ",c);nnz++;
    }
    fputc('\n',out);
    printf("KERNEL_VECTOR %d free_column %d verified_original_rows %d nnz %d\n",k,f,nr,nnz);
    fflush(stdout);
  }
  fclose(out);free(x);free(isfree);free(freecol);
  printf("ALL_ORIGINAL_ROWS_KERNEL_CHECK = PASS; number_of_independent_vectors %d\n",nf);
}
int main(int argc,char **argv){
  if(argc<2||argc>3){fprintf(stderr,"usage: %s matrix_f2.csr [m4ri|pluq]\n",argv[0]);return 2;}
  int nr=0,nc=0;double t=now();mzd_t *A=load_csr(argv[1],&nr,&nc,1);
  printf("INPUT rows %d columns %d words %d load_seconds %.3f\n",nr,nc,(int)A->width,now()-t);fflush(stdout);
  int pluq=argc==3&&strcmp(argv[2],"pluq")==0;
  if(argc==3&&!pluq&&strcmp(argv[2],"m4ri")){fprintf(stderr,"unknown algorithm\n");return 2;}
  rci_t rank=pluq?mzd_echelonize_pluq(A,0):mzd_echelonize_m4ri(A,1,0);
  printf("RANK %lld NULLITY %lld ALGORITHM %s rank_seconds %.3f\n",(long long)rank,(long long)(nc-rank),pluq?"pluq":"m4ri",now()-t);fflush(stdout);
  if(pluq){mzd_free(A);return 0;}
  int *pivots=malloc((rank+1)*sizeof(int));if(!pivots)return 2;int start=0;
  for(rci_t r=0;r<rank;r++){pivots[r]=first_one(A,r,start,nc);if(pivots[r]<0)return 3;start=pivots[r]+1;}
  pivots[rank]=-1;
  for(rci_t r=rank;r<(rci_t)nr;r++)if(first_one(A,r,0,nc)>=0){fprintf(stderr,"nonzero bottom row after echelon\n");return 3;}
  printf("ECHELON_STRUCTURE = PASS\n");fflush(stdout);
  verify_kernel(argv[1],A,nr,nc,pivots);
  free(pivots);mzd_free(A);
  printf("COMPLETE seconds %.3f\n",now()-t);return 0;
}
