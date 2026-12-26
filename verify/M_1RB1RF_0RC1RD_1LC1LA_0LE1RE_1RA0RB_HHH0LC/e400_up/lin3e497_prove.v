From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e222_guard lin3e481_width lin3e28_cert lin3e488_res lin3e488_link lin3e492_cycle lin3e492_quick lin3e497_range lin3e497_map lin3e497_test lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma num_residue n :
 cycle_res (n+56) 20 5 (S (n+65))=Z.of_N (number n).
Proof.
 pose proof (number_eq n) as V. apply (f_equal Z.of_N) in V.
 rewrite !N2Z.inj_add,!N2Z.inj_mul in V.
 pose proof (radix_Z n). pose proof (number_bound n) as (L & U).
 assert (E:p4 (S (n+65))=5444517870735015415413993718908291383296*p4 n).
 { rewrite <-radix_Z,modulus_power. unfold modulus. rewrite N2Z.inj_mul,radix_Z. reflexivity. }
 assert (F:p4 (n+56)=5192296858534827628530496329220096*p4 n).
 { rewrite p4plus. change (p4 56) with 5192296858534827628530496329220096. ring. }
 assert (A:15*Z.of_N (number n)=1600*p4 (n+56)+275+1021*1025*Yq (n+56) 20 5+p4 (S (n+65))*(-53065973080371240854618112000)).
 { unfold Yq,cqK. change (1021^Z.of_nat (5-2)) with 1064332261.
   change (p2 (4*Z.of_nat 20-6-8*Z.of_nat (5-2))) with 1125899906842624.
   change (uK (n+56)) with (4^Z.of_nat (n+56)). rewrite <-p4_eq,E,F. lia. }
 unfold cycle_res. rewrite <-(residue15 _ _ _ _ A). apply Z.mod_small.
 rewrite <-radix_Z,modulus_power. lia.
Qed.
Local Open Scope nat_scope.
Theorem full_test ka : 6<=ka -> next_test_at ka 20 5 9=true.
Proof.
 intro K. destruct (le_dec 56 ka) as [H|H];[|apply early_window;lia].
 unfold next_test_at. rewrite <-compact_size by exact K.
 set (n:=ka-56). assert (D:ka=n+56) by (unfold n;lia).
 replace (ka+9) with (n+65) by lia. replace (ka+4) with (n+60) by lia.
 rewrite D at 2. rewrite num_residue,N2Z.id. apply test_late.
 - unfold child_size,PK. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia.
 - apply (proj2 (min_width ka (n+60) ltac:(lia))). lia.
Qed.
Lemma width_room ka : 6<=ka -> 2*S (ka+9)<=P0K ka.
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia.
Qed.
Theorem next_child_window ka g : 6<=ka -> Z.of_nat g=cycleGap ka 20 5 ->
 (0<=childTest ka 26 7 g)%Z ->
 winC (child_size ka) (ka+4) (ka+9) 0
  (Z.to_N (childTest ka 26 7 g) mod 4^N.of_nat (S (ka+9)))=true.
Proof.
 intros K G Y. exact (eq_trans
   (next_window ka 20 5 g 9 K (width_room ka K) ltac:(lia) ltac:(unfold expOK;lia) G Y)
   (full_test ka K)).
Qed.
