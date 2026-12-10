#include "GmpMinimal.hpp"
std::istream &operator>>(std::istream &in, NativeBigInt &x) {
    std::string text;
    if (!(in >> text)) return in;
    try { x.setDecimal(text); }
    catch (...) { in.setstate(std::ios::failbit); }
    return in;
}
