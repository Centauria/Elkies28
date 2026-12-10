#include "GmpMinimal.hpp"
#include <iostream>
#include <stdexcept>
#if defined(_WIN32)
extern "C" __declspec(dllimport) const char *__gmp_version;
#else
extern "C" const char *__gmp_version;
#endif
int main() {
    static_assert(sizeof(long long) == 8 && sizeof(unsigned long) == 4, "Windows ulong ABI");
    std::cout << "GMP_VERSION=" << __gmp_version << '\n';
    NativeBigInt a; a.setHex("123456789abcdef0fedcba9876543210");
    NativeBigInt b(45143), c(1), g = b;
    c.addmul_ui(a, 1048573).submul_ui(b, 45143);
    a.gcdTo(g);
    if (g.sign() == 0 || c.sign() == 0 || a.bitLengthEstimate() != 125) throw std::runtime_error("GMP ABI selftest");
    NativeBigInt a1 = a;
    a1 += a; a1 -= a;
    if (a1 != a) throw std::runtime_error("copy/add/sub wrong");
    NativeBigInt moved = std::move(a1);
    if (moved != a) throw std::runtime_error("move wrong");
    NativeBigInt d = NativeBigInt(42);
    if (d.str(10) != "42" || d.str(16) != "2a") throw std::runtime_error("GMP decimal/hex IO");
    std::cout << "GMP_ABI_OK version=" << __gmp_version << " value=" << a.str(16) << '\n';
    return 0;
}
