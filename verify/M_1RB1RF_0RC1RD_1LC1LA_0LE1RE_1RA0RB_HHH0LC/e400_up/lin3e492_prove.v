From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e222_guard lin3e481_width lin3e28_cert lin3e488_res lin3e488_link lin3e492_cycle lin3e492_quick lin3e492_map lin3e492_test lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma num_residue n :
 cycle_res (n+38) 12 3 (S (n+44))=Z.of_N (number n).
Proof.
 pose proof (number_eq n) as V. apply (f_equal Z.of_N) in V.
 rewrite !N2Z.inj_add,!N2Z.inj_mul in V.
 pose proof (radix_Z n). pose proof (number_bound n) as (L & U).
 assert (E:p4 (S (n+44))=1237940039285380274899124224*p4 n).
 { rewrite <-radix_Z,modulus_power. unfold modulus. rewrite N2Z.inj_mul,radix_Z. reflexivity. }
 assert (F:p4 (n+38)=75557863725914323419136*p4 n).
 { rewrite p4plus. change (p4 38) with 75557863725914323419136. ring. }
 assert (A:15*Z.of_N (number n)=1600*p4 (n+38)+275+1021*1025*Yq (n+38) 12 3+p4 (S (n+44))*(-49712395556487168000)).
 { unfold Yq,cqK. change (1021^Z.of_nat (3-2)) with 1021.
   change (p2 (4*Z.of_nat 12-6-8*Z.of_nat (3-2))) with 17179869184.
   change (uK (n+38)) with (4^Z.of_nat (n+38)). rewrite <-p4_eq,E,F. lia. }
 unfold cycle_res. rewrite <-(residue15 _ _ _ _ A). apply Z.mod_small.
 rewrite <-radix_Z,modulus_power. lia.
Qed.
Local Open Scope nat_scope.
Theorem full_test ka : 6<=ka -> next_test_at ka 12 3 6=true.
Proof.
 intro K. destruct (le_dec 38 ka) as [H|H];[|apply short_tests;lia].
 unfold next_test_at. rewrite <-compact_size by exact K.
 set (n:=ka-38). assert (D:ka=n+38) by (unfold n;lia).
 replace (ka+6) with (n+44) by lia. replace (ka+4) with (n+42) by lia.
 rewrite D at 2. rewrite num_residue,N2Z.id. apply test_late.
 - unfold child_size,PK. pose proof (fits_digits ka K). lia.
 - apply (proj2 (min_width ka (n+42) ltac:(lia))). lia.
Qed.
Lemma width_room ka : 6<=ka -> 2*S (ka+6)<=P0K ka.
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia.
Qed.
Theorem next_child_window ka g : 6<=ka -> Z.of_nat g=cycleGap ka 12 3 ->
 (0<=childTest ka 18 5 g)%Z ->
 winC (child_size ka) (ka+4) (ka+6) 0
  (Z.to_N (childTest ka 18 5 g) mod 4^N.of_nat (S (ka+6)))=true.
Proof.
 intros K G Y. exact (eq_trans
   (next_window ka 12 3 g 6 K (width_room ka K) ltac:(lia) ltac:(unfold expOK;lia) G Y)
   (full_test ka K)).
Qed.
