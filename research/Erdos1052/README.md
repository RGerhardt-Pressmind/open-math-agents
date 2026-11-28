# Small-prime constraints for Erdős 1052

These files concern a unitary perfect number n with exactly one odd prime z occurring to exponent e ≥ 2. Write a for the exponent of 2 and P for the set of simple odd prime factors. Unitary perfection gives

    (2^a + 1)(z^e + 1) ∏(p+1) = 2^(a+1) z^e ∏p     (p in P).

## Lean results

The file SmallPrimes.lean imports the parent reduction of the small-prime step of Erdős 1052 from Open Math Agents. The project pins formal-conjectures at 9097e2f90e66 and Lean at 4.33.1.

* ForcedSeven.seven_dvd shows 7 divides n whenever z ≥ 11 and a ≡ 2 mod 4. There is no additional restriction on e.
* ForcedSeven.seven_supplier identifies the unique simple prime p supplying 7 for even e when z differs from 13. It must be 13 modulo 42, and either equals 13 or is at least 223.
* CoreExponent.seven_mul_le shows 7j ≤ 2e whenever z ≥ 11, j > 0, q divides z^e+1 and z^j divides q+1. This result also applies to composite q.
* CoreExponent.exists_simple_child shows that if z is 11, 13, 17 or 19 and e=2^k t with k≥4 and 16t<3·2^(k−4), then every odd prime q dividing z^e+1 has a prime factor of q+1 outside {2,z}. Thus the chain through q has a simple odd child under the unitary-perfect hypotheses. This includes all pure powers e=2^k with k≥7.
* ExactCore.sharp_prime shows that when e = 2^s t, t odd and s ≥ 1, at least one odd prime p dividing z^e+1 fails p ≡ 1 mod 2^(s+2), provided z² ≡ 9 mod 16. This applies to 11, 13 and 19. Combining it with the ordinary multiplicative-order condition 2^(s+1) | p−1 gives the exact 2-adic valuation of p−1 for this witness.

* SeventeenSource.no_three_or_seventeen and SeventeenSource.source_once cover the exceptional z=17 class a≡4 mod 8. Neither 3 nor 17 divides a, and 2^a+1 supplies exactly one power of 17.

* SeventeenSmall.five_or_eleven proves that if 17 is the sole repeated odd prime, a≥10 and e≥4, at least one of 5 and 11 divides n. Both would contribute 3 from their numerators, contradicting simplicity of 3.

## Exact finite certificate

For a ≡ 2 mod 4 and 32 | e the program check_frontier.py proves that **241 divides n if z = 11**, and **13 divides n if z = 17**. Run it with Python 3.9 or later. Its output is independent of the Lean file. Both results restrict the possible configurations; the uniform bound on a remains open.

Here are the details underlying the certificate.

1. Since 5 divides 2^a+1, 5 belongs to P. Since 3 divides 5+1, 3 belongs to P. Each of these primes has exponent exactly one on the right of the balance equation. This uses up both primes on the left, and every other member of P is 1 modulo 3. For p in P other than 5, every odd prime factor of p+1 other than z is a distinct member of P, and none reoccurs in another such numerator.
2. For a fixed cutoff C=3000, enumerate the small simple primes in increasing order. A prime may enter the set only when all its simple children (the odd prime factors of p+1 other than z) are already present and have not been supplied. Enumerating both membership choices subject to these tests covers every actual small-prime profile. To prove a specific prime mandatory, omit that prime from the enumeration.
3. To bound the contribution of the larger primes, assign each nonleaf p its least simple child q. This gives disjoint chains since a simple child has at most one parent, and p ≥ 2q−1. Write B(q)=(q+1)/(q−1). A chain from q upwards contributes at most B(q), by the identity (1+1/q) B(2q−1)=B(q) and the monotonicity of B. Beyond a small profile, each continuation starts at the first large parent of a small prime that is still available. The program bounds that parent's B from above by testing the first arithmetically possible parent; an untested parent beyond the prime table is bounded by monotonicity. The other high chains start at high leaves.
4. Each high leaf has the form p=2^k z^j−1 with k≥1 and j≥0. For such a leaf B(p)=1/(1−2/(p+1)). Summing 2/(p+1) over a superset of the high leaves gives a rational S<1; the product of their B factors is at most 1/(1−S). The sums beyond k=32 and j=12 are bounded by geometric series, including their overlap. The exact rational bounds also allow z^e ≥ z^32.
5. A small-prime product already ≥2 contradicts perfection after multiplication by the two remaining factors greater than one. All other enumerated profiles with 241 omitted (z=11) or 13 omitted (z=17) have upper bounds below 2 when a≥11 or a≥12, respectively. In the residue class a≡2 mod 4 the only smaller possibilities are 2, 6 and 10. For a=2 the mandatory components 4, 3 and 5 alone have abundancy 2. For a=6, 65 forces 5 and 13, and their successors force 3 and 7. The components 64, 3, 5, 7 and 13 alone already have abundancy 2. In both cases z^e is an additional component. For a=10, 25 divides 2^10+1 although 5 is simple.

For z=11 the mandatory 241 consumes two powers of 11 via 241+1. It divides neither 2^a+1 (the order of 2 modulo 241 is 24) nor 11^e+1 (the order of 11^32 modulo 241 is odd). Therefore some larger simple prime p satisfies 241 | p+1. Because p is 1 modulo 3, p=241k−1 with k=2 modulo 6. For k=2 and k=8 the candidates are 481=13·37 and 1927=41·47. Thus p≥3373.
