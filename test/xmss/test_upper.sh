#!/usr/bin/env bash

printf 'from XMSS require "params/params-xmss-sha2_10_256.jinc"\n\nrequire "./test_xmss.jazz"\n' > test_xmss-sha2_10_256.jazz
for p in xmssmt-sha2_20_2_256 xmss-sha2_10_256; do
  j=test_xmss-sha2_20_2_256.jazz; [ $p = xmss-sha2_10_256 ] && j=test_xmss-sha2_10_256.jazz
  jasminc -I XMSS=../../ref-jasmin/ -I Stdlib=../../ref-jasmin/stdlib -o $p.s $j
  D=$(for k in SIG_BYTES INDEX_BYTES PK_BYTES SK_BYTES FULL_HEIGHT; do
        printf -- '-D%s=%s ' $k "$(sed -n "s/^param int XMSS_$k = \([0-9]*\);/\1/p" ../../ref-jasmin/params/params-$p.jinc)"
      done)
  cc -O2 $D -o upper-$p test_xmss_upper.c $p.s
done

./upper-xmssmt-sha2_20_2_256 1023 1024 1025 2047 2048

./upper-xmss-sha2_10_256 1022 1023
