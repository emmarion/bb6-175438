From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e13_turn lin3e197_span lin3e203_ret lin3e216_room lin3e221_loop lin3e223_place lin3e224_rear lin3e233_mark lin3e233_train lin3e279_rows lin3e366_train lin3e394_rows lin3e401_scale lin3e409_rows lin3e476_step lin3e51_wakef lin3e525_bridge lin3e525_relay lin3e526_path lin3e529_join lin3e529_room lin3e52_even lin3e53_q3 lin3e540_touch lin3e582_path lin3e59_chain lin3e605_rows lin3e605_split lin3e609_rim lin3e610_rows lin3e610_shift lin3e611_train lin3e612_all lin3e613_leaf lin3e613_rows lin3e615_edit lin3e91_chain lin3e93_sweep lin3r_round lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e605_split lin3e605_rows lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e233_mark lin3e366_train lin3e224_rear lin3e394_rows lin3e526_path lin3e91_chain lin3e401_scale lin3e233_train lin3e582_path lin3e525_relay.
Import ListNotations.
From L3 Require Import lin3e609_rim lin3e525_bridge lin3e529_room lin3e409_rows lin3e279_rows lin3e197_span lin3e203_ret lin3b2_rle lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bigToken carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt.
From L3 Require Import lin3e605_rows lin3e610_rows lin3e610_shift lin3e59_chain lin3e51_wakef lin3e13_turn lin3r_round lin3e53_q3 lin3e52_even lin3e611_train lin3e216_room lin3e612_all lin3e613_leaf lin3e615_edit lin3e613_rows lin3e529_join.
Local Open Scope nat_scope.
Theorem return_plan n bare j Q p b c d ds row ss u x :
 let k:=level n in let r:=atDate k Q in
 let e:=sizeD (child_size (d::ds)) (p-2) in let Rt:=right_at bare j in
 let w:=newRows (d::ds) (row::ss) r p in
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (power p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) (p-2)))%Z ->
 shortPath d ds row ss r -> scales3 (child_size (d::ds)) (p-2) ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 crossed_rows (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) p b Rt c ->
 exists R v last,snd (exitRear bare j e (b mod 4))=den R 0inf /\
 (p4 (j+e)<=Z.of_nat v)%Z /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Proof.
 intros k r e Rt w Room Min Size (Fund & Top) Short Scale Carry Rows.
 assert (J:2<=j) by lia. unfold w,newRows,exitRear.
 destruct (Nat.eqb (b mod 4) (if bare then 0 else 1)) eqn:B.
 - apply Nat.eqb_eq in B.
   destruct (restore_both _ _ _ _ _ _ _ _ _ _ _ Scale J Size Top B Rows)
     as (v & Bs & V & Price & Ge & Run & Gap).
   set (h:=height (d::ds) p (farSize bare j)) in *.
   destruct (finite_after h) as (R & F).
   specialize (Gap R (upperP (level n))). rewrite <-F in Gap.
   destruct (shift_room n (Fb1R (S n)) Q u x Bs v (lin3e197_span.behind h 0 0inf) R _
      Room Carry Ge V Gap) as (dst & Move & A).
   exists R,(v-2),dst. rewrite (change_token _ _ _ _ _ _ _ Short).
   replace (v-2+2) with v by lia. split;[exact F|]. split.
   + rewrite Nat2Z.inj_sub by lia. refine (Z.le_trans _ _ _ (compare_p4 _ _ _) Price).
     unfold h,height,farSize,e. destruct bare;lia.
   + exact (conj (progress_trans _ _ _ _ Run Move) A).
 - apply Nat.eqb_neq in B. unfold Rt in Rows.
   destruct (through_rows _ _ _ _ _ _ _ _ _ _ _ Scale J (conj Fund Top) Size Rows)
     as (s & Path & Kept).
   destruct bare.
   + destruct (restore_positive _ _ _ _ _ _ _ _ _ _ _ Min Scale Size Top B Path Kept)
       as (v & Bs & Price & Ge & Run & Gap).
     set (h:=endSize (sizeD (child_size (d::ds)) (p-2)) (paySize j (b mod 4))) in *.
     destruct (lin3e53_q3.Fin_fzV h) as (R & F).
     specialize (Gap R (upperP (level n))). rewrite <-F in Gap.
     rewrite <- (lin3e13_turn.rs_tl0_rep v (lin3e52_even.fzV h 0inf)) in Gap.
     destruct (shift_room_word n (Fb1R (S n)) Q u x Bs (repeat Tp (S v)) (lin3e52_even.fzV h 0inf) R _
        Room Carry Ge eq_refl Gap) as (last & Move & A).
     exists R,v,last. rewrite (change_token _ _ _ _ _ _ _ Short).
     split;[exact F|]. split.
     * refine (Z.le_trans _ _ _ (compare_p4 _ _ _) Price).
       unfold e,paySize. destruct (Nat.eqb (b mod 4) 1);lia.
     * exact (conj (progress_trans _ _ _ _ Run Move) A).
   + destruct (restore_frozen _ _ _ _ _ _ _ _ _ _ _ Scale Size B Kept)
       as (v & Bs & V & Price & Ge & Run & Gap).
     set (h:=height (d::ds) p (farSize false j)) in *.
     destruct (lin3e59_chain.Fin_fzB h 0inf (ex_intro _ (@nil run) eq_refl)) as (R & F).
     specialize (Gap R (upperP (level n))). rewrite <-F in Gap.
     rewrite <- (lin3e13_turn.rs_tl0_rep v (fzB h 0inf)) in Gap.
     destruct (shift_room_word n (Fb1R (S n)) Q u x Bs (repeat Tp (S v)) (fzB h 0inf) R _
        Room Carry Ge eq_refl Gap) as (last & Move & A).
     exists R,v,last. rewrite (change_token _ _ _ _ _ _ _ Short).
     split;[exact F|]. split.
     * refine (Z.le_trans _ _ _ (compare_p4 _ _ _) Price).
       unfold h,height,farSize,e. lia.
     * split;[|exact A]. rewrite Run in Path. exact (evstep_progress_trans _ _ _ _ Path Move).
Qed.
