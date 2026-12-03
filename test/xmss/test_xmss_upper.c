/* Signs "abc" at the given indices with the Jasmin xmssmt_sign_jazz and checks each signature with
 * the Jasmin xmssmt_sign_open_jazz, using one key from xmssmt_keypair_jazz. Only libc is used; the
 * sizes come from the parameter file (-DSIG_BYTES=... -DINDEX_BYTES=... -DPK_BYTES=...
 * -DSK_BYTES=... -DFULL_HEIGHT=...).
 *
 *   ./upper-xmssmt-sha2_20_2_256 1023 1024 1025 2047 2048     upper-layer leaf order (XMSS^MT)
 *   ./upper-xmss-sha2_10_256 1022 1023                        last index idx = 2^h - 1
 *
 * For each index the secret key from keygen is copied, its index field is set to that index (the
 * state it has after that many signatures), and one signature is made and opened. With
 * UPPER_DUMP=<file>, each line "idx <idx> pk <hex> sig <hex>" is appended to that file, for
 * checking with another implementation. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define OID_LEN 4

extern int xmssmt_keypair_jazz(uint8_t *pk, uint8_t *sk);
extern int xmssmt_sign_jazz(uint8_t *sk, uint8_t *sm, size_t *smlen, const uint8_t *m, size_t mlen);
extern int xmssmt_sign_open_jazz(uint8_t *m, size_t *mlen, const uint8_t *sm, size_t smlen,
                                 const uint8_t *pk);

/* #randombytes for key generation */
uint8_t *__jasmin_syscall_randombytes__(uint8_t *x,
                                        uint64_t xlen) __asm__("__jasmin_syscall_randombytes__");
uint8_t *__jasmin_syscall_randombytes__(uint8_t *x, uint64_t xlen) {
    FILE *f = fopen("/dev/urandom", "rb");
    if (!f || fread(x, 1, xlen, f) != xlen) {
        perror("/dev/urandom");
        exit(1);
    }
    fclose(f);
    return x;
}

int main(int argc, char **argv) {
    static uint8_t pk[OID_LEN + PK_BYTES], sk0[OID_LEN + SK_BYTES], sk[OID_LEN + SK_BYTES];
    static uint8_t sm[SIG_BYTES + 3], m[SIG_BYTES + 3];
    const uint8_t msg[3] = {'a', 'b', 'c'};
    int i, failures = 0;

    xmssmt_keypair_jazz(pk, sk0);
    printf("full height %d, %d index bytes, %d-byte signatures\n", FULL_HEIGHT, INDEX_BYTES,
           SIG_BYTES);
    for (i = 1; i < argc; i++) {
        unsigned long long idx = strtoull(argv[i], NULL, 0);
        size_t smlen = 0, mlen = 0;
        int k, s, o;
        memcpy(sk, sk0, sizeof(sk));
        for (k = 0; k < INDEX_BYTES; k++)
            sk[OID_LEN + k] = (uint8_t)(idx >> (8 * (INDEX_BYTES - 1 - k)));
        s = xmssmt_sign_jazz(sk, sm, &smlen, msg, sizeof(msg));
        o = xmssmt_sign_open_jazz(m, &mlen, sm, smlen, pk);
        printf("idx %llu: sign ret %d, index field ", idx, s);
        for (k = 0; k < INDEX_BYTES; k++) printf("%02x", sm[k]);
        printf(", sign_open ret %d (expected 0)\n", o);
        failures += (s != 0 || o != 0);
        if (getenv("UPPER_DUMP")) {
            FILE *d = fopen(getenv("UPPER_DUMP"), "a");
            if (!d) {
                perror("UPPER_DUMP");
                return 1;
            }
            fprintf(d, "idx %llu pk ", idx);
            for (k = 0; k < OID_LEN + PK_BYTES; k++) fprintf(d, "%02x", pk[k]);
            fprintf(d, " sig ");
            for (k = 0; k < SIG_BYTES; k++) fprintf(d, "%02x", sm[k]);
            fprintf(d, "\n");
            fclose(d);
        }
    }
    printf("%s\n", failures ? "FAIL: a signature with sign ret 0 did not verify"
                            : "all signatures verified");
    return failures != 0;
}