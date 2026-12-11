// If a GMP-backed verifier is added here, remember that FLINT's nmod_mat_t
// is a rectangular struct (mat->entries, mat->r / c, rows), not an array of
// big integers.  Use the public nmod_mat_get_entry / set_entry accessors.
// The existing IndependentIntDet and NativeRowVerifier are independent of
// this optional experiment and of the FLINT residue producer.
// No executable code is retained in this candidate file.
