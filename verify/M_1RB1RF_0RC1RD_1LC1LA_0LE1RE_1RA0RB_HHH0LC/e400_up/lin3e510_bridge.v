From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e508_size lin3e83_law lin3e92_crossz lin3e481_width lin3e488_link lin3e488_res lin3e492_cycle lin3e492_quick lin3e510_size lin3e510_two lin3e510_cert lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cycle_small ka i j m y :
 (2<=j)%nat -> (i=m+2*j)%nat ->
 15*Z.of_N y=smallA m j+p4 ka*smallB m j ->
 8*Z.of_N y<p4 (ka+widthR m) ->
 cycle_res ka i j (ka+widthR m)=Z.of_N y.
Proof.
 intros J I E U. unfold cycle_res.
 assert (V:15*Z.of_N y=1600*p4 ka+275+1021*1025*Yq ka i j+p4 (ka+widthR m)*0).
 { rewrite (splitY ka i m j J I),E. unfold smallA,smallB. ring. }
 rewrite <-(lin3e488_res.residue15 _ _ _ _ V). apply Z.mod_small;lia.
Qed.
Local Open Scope nat_scope.
Lemma child_space ka m : 18<=m<=ka ->
 2*(ka+widthR m)<=P0K ka /\ 2*(ka+4)+(ka+widthR m-1)+2<=child_size ka.
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)). unfold child_size,PK,widthR,pK in *. lia.
Qed.
Theorem child_all ka i j m :
 18<=m<=ka -> 2<=j<=m -> i=m+2*j ->
 let d:=widthR m-1 in
 2*S (ka+d)<=P0K ka /\ next_test_at ka i j d=true.
Proof.
 intros K J I d.
 set (h:=ka+widthR m-1).
 assert (A:ka+d=h) by (unfold d,h,widthR;lia).
 assert (B:S h=ka+widthR m) by (unfold h,widthR;lia).
 destruct (child_space ka m K) as [C D]. fold h in D.
 split;[rewrite A,B;exact C|].
 destruct (amount_child ka m j ltac:(lia) J) as (y & E & L & U).
 pose proof (cycle_small ka i j m y (proj1 J) I E U) as Y.
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,B. exact U. }
 destruct (two_words ka m j y K J E M) as (R & F & G).
 assert (P:(4*N.of_nat (child_size ka)+7<=y)%N).
 { unfold childN in L. rewrite (compact_size ka ltac:(clear - K;lia)).
   pose proof (quad_pos ka). clear - L H. lia. }
 unfold next_test_at. rewrite A,B,Y,N2Z.id,<-compact_size by (clear - K;lia).
 apply by_prices;try assumption.
 - unfold h,widthR. clear - K. lia.
 - unfold h,widthR. clear - K. lia.
 - clear - D. lia.
 - apply (proj2 (min_width ka (ka+4) ltac:(clear - K;lia))). lia.
Qed.
