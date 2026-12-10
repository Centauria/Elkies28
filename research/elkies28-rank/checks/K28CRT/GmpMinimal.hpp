#pragma once
// Minimal declarations for GMP's stable C ABI. This is NOT a numerics algorithm.
// Its accompanying script builds the import library from GMP_jll's actual DLL,
// pins the header to mp_limb_t = uint64_t, and checks a known arithmetic selftest.
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <string>
#include <utility>

struct __mpz_struct {
    int _mp_alloc;
    int _mp_size;
    std::uint64_t *_mp_d;
};
using mpz_t = __mpz_struct[1];
using mpz_ptr = __mpz_struct *;
using mpz_srcptr = const __mpz_struct *;
#if defined(_WIN32)
extern "C" __declspec(dllimport) const char *__gmp_version;
#endif

class NativeBigInt {
    mpz_t z;
public:
    NativeBigInt();
    NativeBigInt(long v);
    NativeBigInt(const NativeBigInt &x);
    NativeBigInt(NativeBigInt &&x) noexcept;
    NativeBigInt &operator=(const NativeBigInt &x);
    NativeBigInt &operator=(NativeBigInt &&x) noexcept;
    ~NativeBigInt();
    void setDecimal(const std::string &text);
    void setHex(const std::string &text);
    NativeBigInt &operator+=(const NativeBigInt &x);
    NativeBigInt &operator-=(const NativeBigInt &x);
    NativeBigInt &negate();
    NativeBigInt &addmul_ui(const NativeBigInt &x, unsigned long v);
    NativeBigInt &submul_ui(const NativeBigInt &x, unsigned long v);
    void gcdTo(NativeBigInt &out) const;
    int sign() const;
    bool operator==(const NativeBigInt &x) const;
    bool operator!=(const NativeBigInt &x) const;
    std::size_t bitLengthEstimate() const;
    std::string str(int base = 10) const;
};
std::istream &operator>>(std::istream &in, NativeBigInt &x);
