#pragma once
constexpr int CblasRowMajor = 101, CblasNoTrans = 111;
extern "C" __declspec(dllimport) void cblas_dgemm(int,int,int,int,int,int,double,const double*,int,const double*,int,double,double*,int);
extern "C" __declspec(dllimport) void openblas_set_num_threads(int);
