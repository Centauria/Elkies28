#include "GmpMinimal.hpp"
#include <stdexcept>
// Official stable GMP C ABI; version/limb assumptions are recorded and tested.
extern "C" {
void __gmpz_init(mpz_ptr);
void __gmpz_clear(mpz_ptr);
int __gmpz_set_str(mpz_ptr, const char *, int);
void __gmpz_set_si(mpz_ptr, long);
void __gmpz_set(mpz_ptr, mpz_srcptr);
char *__gmpz_get_str(char *, int, mpz_srcptr);
void __gmpz_sub(mpz_ptr, mpz_srcptr, mpz_srcptr);
void __gmpz_neg(mpz_ptr, mpz_srcptr);
void __gmpz_add(mpz_ptr, mpz_srcptr, mpz_srcptr);
void __gmpz_addmul_ui(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_submul_ui(mpz_ptr, mpz_srcptr, unsigned long);
void __gmpz_gcd(mpz_ptr, mpz_srcptr, mpz_srcptr);
int __gmpz_cmp(mpz_srcptr, mpz_srcptr);
std::size_t __gmpz_sizeinbase(mpz_srcptr, int);
}
NativeBigInt::NativeBigInt() { __gmpz_init(z); }
NativeBigInt::NativeBigInt(long v) { __gmpz_init(z); __gmpz_set_si(z, v); }
NativeBigInt::NativeBigInt(const NativeBigInt &x) { __gmpz_init(z); __gmpz_set(z, x.z); }
NativeBigInt::NativeBigInt(NativeBigInt &&x) noexcept {
    __gmpz_init(z); std::swap(z[0], x.z[0]);
}
NativeBigInt &NativeBigInt::operator=(const NativeBigInt &x) {
    if (this != &x) __gmpz_set(z, x.z);
    return *this;
}
NativeBigInt &NativeBigInt::operator=(NativeBigInt &&x) noexcept {
    if (this != &x) std::swap(z[0], x.z[0]);
    return *this;
}
NativeBigInt::~NativeBigInt() { __gmpz_clear(z); }
void NativeBigInt::setDecimal(const std::string &text) {
    if (text.empty() || __gmpz_set_str(z, text.c_str(), 10) != 0) throw std::runtime_error("invalid integer");
}
void NativeBigInt::setHex(const std::string &text) {
    if (text.empty() || __gmpz_set_str(z, text.c_str(), 16) != 0) throw std::runtime_error("invalid hex integer");
}
NativeBigInt &NativeBigInt::operator+=(const NativeBigInt &x) { __gmpz_add(z, z, x.z); return *this; }
NativeBigInt &NativeBigInt::operator-=(const NativeBigInt &x) { __gmpz_sub(z, z, x.z); return *this; }
NativeBigInt &NativeBigInt::negate() { __gmpz_neg(z, z); return *this; }
NativeBigInt &NativeBigInt::addmul_ui(const NativeBigInt &x, unsigned long v) { __gmpz_addmul_ui(z, x.z, v); return *this; }
NativeBigInt &NativeBigInt::submul_ui(const NativeBigInt &x, unsigned long v) { __gmpz_submul_ui(z, x.z, v); return *this; }
void NativeBigInt::gcdTo(NativeBigInt &out) const { __gmpz_gcd(out.z, out.z, z); }
int NativeBigInt::sign() const { return (z[0]._mp_size > 0) - (z[0]._mp_size < 0); }
bool NativeBigInt::operator==(const NativeBigInt &x) const { return sign() == x.sign() && __gmpz_cmp(z, x.z) == 0; }
bool NativeBigInt::operator!=(const NativeBigInt &x) const { return !(*this == x); }
std::size_t NativeBigInt::bitLengthEstimate() const { return __gmpz_sizeinbase(z, 2); }
std::string NativeBigInt::str(int base) const {
    std::string text(__gmpz_sizeinbase(z, std::abs(base)) + 2, '\0');
    __gmpz_get_str(text.data(), base, z);
    text.resize(std::strlen(text.data()));
    return text;
}
