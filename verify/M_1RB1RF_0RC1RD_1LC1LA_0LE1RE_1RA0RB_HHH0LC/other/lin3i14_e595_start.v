From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e36_res lin3e96_ind lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e216_room lin3e359_return lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e476_step lin3i14_e476_step lin3e221_blocks lin3e228_loop lin3e491_slot lin3i14_e491_instances lin3e499_train lin3e371_lift lin3e371_row lin3e369_depth lin3e368_origin lin3e227_start lin3e494_front lin3e223_cycle lin3e502_tower lin3e500_price lin3e506_start lin3e540_entry lin3i14_e532_entry lin3i14_e540_touch lin3e525_bridge lin3e502_date lin3e501_instances lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem priced_start n i src :
 let ka:=level n in 6<=ka -> entryAt n i src ->
 exists j c, lin3e506_start.reserve ka j /\ src -[tm]->+ c /\
 stage n (Fb1R (S n)) i 0 true (firstHeight ka) (zStart ka j) c.
Proof.
 intros ka K (bare & q & gd & (_ & E & _) & <- & G & ->).
 destruct (le_dec 20 ka) as [H|H].
 - destruct (regular_raised36 n gd (right_at bare q) (reserve_at bare q) K E G)
      as (j & h & ([Y Hi] & Cost) & A & _ & s & m & C & V & P).
   destruct (store_train (throughD ka (depthD ka)) h (right_at bare q)
       j (right_finite bare q)) as (R & Stored & Eq).
   fold ka in P. rewrite (Eq ka) in P.
   exists j. eexists. split;[exact (conj Y Hi)|].
   split;[exact P|]. exists R. split.
   + exists h,bare,q. exact (conj eq_refl (conj (first_credit _ _ _ Cost) Stored)).
   + unfold freeAt. fold ka.
     assert (D:0<first_date ka) by (unfold first_date;apply Nat.div_str_pos;lia).
     rewrite (proj2 (Nat.ltb_lt _ _) D).
     split;[exact A|]. exists s,m. exact (conj C (conj V eq_refl)).
 - assert (Limit:ka<=19) by lia. clear H.
   destruct (regular_return28 n gd (right_at bare q) (reserve_at bare q) K E G)
    as (f & W & s & x & u & v & j & h & (Far & _) & _ & C & Sm & Band & (V & Cost & Val & _) & Path).
   rename E into Cap. set (R:=right_at bare q) in *. set (z:=depthD ka). set (E:=throughD ka z).
   assert (J:3<=j).
   { pose proof (compare_p4 1 (S E) ltac:(lia)) as H. change (4<=p4 (S E))%Z in H.
     fold ka z E in V. clear - V H. lia. }
   assert (I:i0K ka+4<=firstIndex false 14).
   { change (i0K ka+4<=28). unfold i0K. pose proof (Nat.Div0.mul_div_le ka 2). lia. }
   assert (L:2*fourMore 14<=cntA (S n) false)
     by (pose proof (kL_ge (S n));unfold cntA,fourMore;destruct (Nat.even (S n));lia).
   pose proof (proj2 (bounds20 ka K) Limit) as B.
   pose proof (window_checks ka 20 3 5 ltac:(lia) B) as Check.
   pose proof (window_both ka false 18 20 3 5 ltac:(unfold firstIndex,origin in *;lia) eq_refl B) as Fits.
   assert (A:pairBase ka false 14+10<=pairBase ka false 18+10)
    by (unfold pairBase,firstIndex,origin;lia).
   assert (S0':stripe ka 26 5=blocks ka 26 5).
   { change (i0K ka+4<=28) in I. eapply stripe_blocks;[lia|lia|exact Fits|].
     unfold pairBase,firstIndex,origin. lia. }
   fold ka z E in Path. rewrite S0' in Path.
   destruct (lift_token n false 14 _ 20 3 (Lres (S n) (Fb1R (S n))) (trainE E h R) u v j
     I eq_refl L Fits A (proj1 (Check 0 ltac:(lia))) (proj1 (Check 1 ltac:(lia))) C J)
     as (dst & Q & Next).
   destruct (store_train E h R j (right_finite bare q)) as (Rt & Stored & Eq). rewrite (Eq ka) in Next.
   exists j,dst. split.
   + split;[exact V|]. rewrite Val. exact (train_price _ _ _ _ _ K Sm Band).
   + split;[exact (progress_trans _ _ _ _ Path Q)|]. exists Rt. split.
     * exists h,bare,q. split;[reflexivity|]. split;[|exact Stored].
       apply first_credit. eapply Z.le_trans;[|exact Cost]. apply Z.sub_le_mono_r. exact Far.
     * unfold freeAt. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) (proj2 (correct_date ka 0) ltac:(lia))).
       exact Next.
Qed.
