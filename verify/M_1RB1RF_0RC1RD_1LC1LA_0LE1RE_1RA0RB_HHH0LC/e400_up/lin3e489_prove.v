From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e485_clock lin3e222_guard lin3e481_width lin3e28_cert lin3e488_res lin3e488_link lin3e489_map lin3e489_test lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma num_residue n :
 child_res (n+20) (S (n+25))=Z.of_N (number n).
Proof.
 pose proof (number_eq n) as V. apply (f_equal Z.of_N) in V.
 rewrite !N2Z.inj_add,!N2Z.inj_mul in V.
 pose proof (radix_Z n). pose proof (number_bound n) as (L & U).
 assert (E:p4 (S (n+25))=4503599627370496*p4 n).
 { rewrite <-radix_Z,modulus_power. unfold modulus. rewrite N2Z.inj_mul,radix_Z. reflexivity. }
 assert (F:p4 (n+20)=1099511627776*p4 n).
 { rewrite p4plus. change (p4 20) with 1099511627776. ring. }
 assert (A:15*Z.of_N (number n)=34574126285075+11922112513600*p4 (n+20)+p4 (S (n+25))*(-2910672000)).
 { rewrite E,F. lia. }
 unfold child_res. rewrite <-(residue15 _ _ _ _ A). apply Z.mod_small.
 rewrite <-radix_Z,modulus_power. lia.
Qed.
Local Open Scope nat_scope.
Theorem all_tests ka : 6<=ka -> arith_test ka (ka+5)=true.
Proof.
 intro K. destruct (le_dec 20 ka) as [H|H];[|apply early_tests;lia].
 unfold arith_test. rewrite <-compact_size by exact K.
 set (n:=ka-20). assert (D:ka=n+20) by (unfold n;lia).
 replace (ka+5) with (n+25) by lia. replace (ka+4) with (n+24) by lia.
 rewrite D at 2. rewrite num_residue,N2Z.id. apply test_late.
 - unfold child_size,PK. pose proof (fits_digits ka K). lia.
 - apply (proj2 (min_width ka (n+24) ltac:(lia))). lia.
Qed.
Theorem child_window ka : 6<=ka -> 4100<=reserve10 ka ->
 (0<childTest ka 10 3 (reserve10 ka))%Z ->
 winC (child_size ka) (ka+4) (ka+5) 0
  (Z.to_N (childTest ka 10 3 (reserve10 ka)) mod 4^N.of_nat (S (ka+5)))=true.
Proof.
 intros K W H. rewrite (compact_window _ _ K (fits_digits ka K) W H).
 exact (all_tests ka K).
Qed.
