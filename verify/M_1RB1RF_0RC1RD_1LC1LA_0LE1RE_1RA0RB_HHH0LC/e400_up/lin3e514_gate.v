From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e83_law lin3e92_crossz lin3e481_width lin3e488_link lin3e492_quick lin3e510_cert lin3e510_bridge lin3e514_wide lin3e510_size.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma room_twice ka m : 18<=ka /\ 18<=m<=2*ka ->
 2*(ka+widthR m)<=P0K ka /\ 2*(ka+4)+(ka+widthR m-1)+2<=child_size ka.
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)). unfold child_size,PK,widthR,pK in *. lia.
Qed.
Theorem larger_child ka i j m :
 18<=ka /\ 18<=m<=2*ka -> 2<=j<=m -> i=m+2*j ->
 let d:=widthR m-1 in
 2*S (ka+d)<=P0K ka /\ next_test_at ka i j d=true.
Proof.
 intros K J I d.
 set (h:=ka+widthR m-1).
 assert (A:ka+d=h) by (unfold d,h,widthR;lia).
 assert (B:S h=ka+widthR m) by (unfold h,widthR;lia).
 destruct (room_twice ka m K) as [C D]. fold h in D.
 split;[rewrite A,B;exact C|].
 destruct (amount_child ka m j ltac:(lia) J) as (y & E & L & U).
 pose proof (cycle_small ka i j m y (proj1 J) I E U) as Y.
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,B. exact U. }
 destruct (wide_words ka m j y K J E M) as (R & F & G).
 assert (P:(4*N.of_nat (child_size ka)+7<=y)%N).
 { unfold lin3e510_size.childN in L. rewrite (compact_size ka ltac:(clear - K;lia)).
   pose proof (quad_pos ka). clear - L H. lia. }
 unfold next_test_at. rewrite A,B,Y,N2Z.id,<-compact_size by (clear - K;lia).
 apply by_prices;try assumption.
 - unfold h,widthR. clear - K. lia.
 - unfold h,widthR. clear - K. lia.
 - clear - D. lia.
 - apply (proj2 (min_width ka (ka+4) ltac:(clear - K;lia))). lia.
Qed.
