From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e92_inv lin3e482_checkwin lin3e222_guard lin3e481_width lin3e28_cert lin3e488_link lin3e492_cycle lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition next_test_at ka i j d :=
 wquick (Z.to_N (92*((p4 ka-1)/3)+24)) (ka+4) (ka+d) 0
   (Z.to_N (cycle_res ka i j (S (ka+d)))).
Theorem next_window ka i j g d :
 6<=ka -> 2*S (ka+d)<=P0K ka -> 2<=j -> expOK i j ->
 Z.of_nat g=cycleGap ka i j ->
 (0<=childTest ka (i+6) (S (S j)) g)%Z ->
 winC (child_size ka) (ka+4) (ka+d) 0
 (Z.to_N (childTest ka (i+6) (S (S j)) g) mod 4^N.of_nat (S (ka+d)))=
 next_test_at ka i j d.
Proof.
 intros K W J E G H.
 pose proof (cycle_digits ka i j g (S (ka+d)) ltac:(lia) W J E G) as T.
 unfold next_test_at. rewrite numeric_width,compact_size by exact K.
 rewrite <-T,Z2N.inj_mod by (rewrite ?p4_eq;try lia;apply Z.pow_nonneg;lia).
 rewrite <-(radix_Z (S (ka+d))). rewrite N2Z.id. reflexivity.
Qed.
Lemma short_tests ka : 6<=ka<38 -> next_test_at ka 12 3 6=true.
Proof.
 intro K. assert (A:forallb (fun k=>next_test_at k 12 3 6) (seq 6 32)=true)
   by (vm_compute;reflexivity).
 rewrite forallb_forall in A. apply A. apply in_seq. lia.
Qed.
