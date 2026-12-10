// Export the checked literal projection, without running its blocked LU main.
#if defined(K28_GENERATOR_FILE)
// The override is generated and pinned by FlintReplay --build.
#define main k28_validated_original_main_unused
#include K28_GENERATOR_FILE
#undef main
#elif defined(K28_EXPORT_ONLY) && K28_EXPORT_ONLY
#define main k28_validated_original_main_unused
#include "ExactBlockedDet.cpp"
#undef main
#else
#error "must define K28_GENERATOR_FILE or use -DK28_EXPORT_ONLY=1 beside the checked generator"
#endif

#include <cstdint>
#include <fstream>
#include <iostream>

int main(int argc, char** argv) try {
    if (argc != 8) {
        std::cerr << "flint-projector MATRIX PRIME ROW_IDS OPS OUT_DIR SLAB_WIDTH PANEL\n";
        return 2;
    }
    const long p_arg = std::stol(argv[2]);
    if (argv[6] != std::string("128") || argv[7] != std::string("192"))
        throw std::runtime_error("this replay requires the pinned slab128/panel192 tape");
    const int p = int(p_arg), slab = 128;
    Fp fp(p);
    if (p_arg != p || !is_prime(p) || slab < 1 || slab > 160)
        throw std::runtime_error("bad prime/slab");
    std::ifstream a(argv[1]);
    int m, n;
    if (!(a >> m >> n) || n <= 0 || m < n)
        throw std::runtime_error("bad signed matrix header");
    const auto r = literal_minor(a, m, n, argv[3], argv[4], fp, slab);
    if (p <= r.n) throw std::runtime_error("prime too small for central core residues");
    const std::string dir = argv[5];
    const std::string name = dir + "/campaign-core-" + argv[2] + ".bin";
    std::ofstream out(name, std::ios::binary);
    const uint64_t magic = 0x3154454f4352384bULL, prime = p, n_out = r.n;
    out.write(reinterpret_cast<const char*>(&magic), 8);
    out.write(reinterpret_cast<const char*>(&prime), 8);
    out.write(reinterpret_cast<const char*>(&n_out), 8);
    auto put = [&](double x) {
        const int v = fp.balance(static_cast<int>(fp.reduce(x)));
        out.write(reinterpret_cast<const char*>(&v), 4);
    };
    for (double x : r.a) put(x);
    out.close();
    if (!out) throw std::runtime_error("core write");

    std::ofstream factor(name + ".factor");
    const int sign = r.sign < 0 ? p - 1 : 1;
    factor << sign << '\n';
    factor.close();
    if (!factor) throw std::runtime_error("factor write");
    std::cout << "ORIGINAL_EXPORT p=" << p << " raw_selected_dim=" << n
              << " core_dim=" << r.n << " factor=" << sign
              << " output=" << name << '\n';
    return 0;
} catch (const std::exception& e) {
    std::cerr << "EXPORT_ERROR " << e.what() << '\n';
    return 1;
}
