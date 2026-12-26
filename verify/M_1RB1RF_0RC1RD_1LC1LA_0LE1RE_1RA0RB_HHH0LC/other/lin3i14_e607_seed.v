From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e137_cnt lin3e216_room lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e228_loop lin3e359_return lin3e366_join lin3e368_origin lin3e369_depth lin3e36_res lin3e371_drain lin3e371_lift lin3e371_row lin3e476_step lin3i14_e476_step lin3i14_e491_instances lin3e491_slot lin3e494_front lin3e500_price lin3e502_date lin3e502_tower lin3e525_bridge lin3e540_entry lin3e91_chain lin3e96_ind lin3e607_train lin3e607_rise lin3i14_e602_seed lin3e607_joinv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem tag_seed n src bare q lim :
 let ka:=level n in
 6<=ka -> tag28 n (Fb1R (S n)) (right_at bare q) (3*p4 (reserve_at bare q))%Z lim src ->
 exists h j c,within lim h /\ src -[tm]->+ c /\ measuredSeed n bare q h j c.
Proof.
 intros ka K Input.
 destruct (le_dec 20 ka) as [H|H].
 - destruct (tag_rise _ _ _ _ _ _ K Input)
      as (j & h & Max & ([Y Hi] & Cost) & A & _ & s & m & C & V & P).
   destruct (store_train (throughD ka (depthD ka)) h (right_at bare q)
       j (right_finite bare q)) as (R & Stored & Eq).
   fold ka in P. rewrite (Eq ka) in P.
   exists h,j. eexists. split;[exact Max|]. split;[exact P|].
   split;[exact (conj Y Hi)|]. split;[exact (first_credit _ _ _ Cost)|].
   exists R. split;[exact Stored|].
   unfold freeAt. fold ka.
     assert (D:0<first_date ka) by (unfold first_date;apply Nat.div_str_pos;lia).
     rewrite (proj2 (Nat.ltb_lt _ _) D).
     split;[exact A|]. exists s,m. exact (conj C (conj V eq_refl)).
 - assert (Limit:ka<=19) by lia. clear H.
   destruct Input
    as (f & W & s & x & u & v & j & h & Max & (Far & _) & _ & C & Sm & Band & (V & Cost & Val & _) & Path).
   set (R:=right_at bare q) in *. set (z:=depthD ka). set (E:=throughD ka z).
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
   exists h,j,dst. split;[exact Max|]. split;[exact (progress_trans _ _ _ _ Path Q)|].
   split.
   + split;[exact V|]. rewrite Val. exact (train_price _ _ _ _ _ K Sm Band).
   + split.
     * apply first_credit. eapply Z.le_trans;[|exact Cost]. apply Z.sub_le_mono_r. exact Far.
     * exists Rt. split;[exact Stored|]. unfold freeAt. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) (proj2 (correct_date ka 0) ltac:(lia))).
       exact Next.
Qed.
