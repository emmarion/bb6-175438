From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e13_turn lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e233_mark lin3e233_train lin3e279_rows lin3e366_train lin3e394_rows lin3e401_scale lin3e41_tow lin3e42_fast lin3e476_step lin3e525_bridge lin3e525_relay lin3e526_path lin3e529_join lin3e529_room lin3e540_touch lin3e582_path lin3e584_plan lin3e584_row lin3e605_split lin3e610_shift lin3e612_all lin3e615_edit lin3e620_light lin3e621_exit lin3e621_rows lin3e687_plan lin3e687_row lin3e91_chain lin3e93_sweep lin3r_round lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e41_tow lin3e233_mark lin3e366_train lin3e224_rear lin3e394_rows lin3e526_path lin3e91_chain lin3e401_scale lin3e233_train lin3e584_plan lin3e582_path lin3e525_relay.
Import ListNotations.
From L3 Require Import lin3e525_bridge lin3e529_room lin3e20_zone lin3e279_rows lin3b2_rle lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bigToken carryData lin3e281_clear.cleared zoneT freeAt.
From L3 Require Import lin3e610_shift lin3e13_turn lin3r_round lin3e612_all lin3e615_edit lin3e529_join lin3e621_rows lin3e621_exit lin3e620_light.
Local Open Scope nat_scope.
Local Opaque exitRear atDate level altitude lin3e597_height.contactHeight.
From L3 Require Import lin3e20_zone lin3e42_fast lin3e584_row lin3e687_row lin3e687_plan lin3e93_sweep.
Local Open Scope nat_scope.
Lemma depth_profile k z ds :
 7<=k -> sizeD (child_size ds) (dbAt k z-2)=altitude k (S z) ->
 RegA (dP (profile k z)) /\ child_size ds=S (Pnx (dP (profile k z))).
Proof.
 intros K H. split;[exact (regA_PL k (S (S (rowIndex z))) ltac:(lia))|].
 destruct (touch_prices k z) as [E D]. unfold sizeD,z3 in H. unfold Pnx. lia.
Qed.
Theorem bounded_at z n bare j Q p b c d ds row ss u x :
 let k:=level n in let r:=atDate k Q in
 let e:=sizeD (child_size (d::ds)) (p-2) in let Rt:=right_at bare j in
 let w:=newRows (d::ds) (row::ss) r p in
 7<=k -> p=dbAt k z -> e=altitude k (S z) ->
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (Z.of_nat b<=p4 (z3 (child_size (d::ds)) (p-2)))%Z ->
 shortPath d ds row ss r -> scales3 (child_size (d::ds)) (p-2) ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 crossed_rows (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) p b Rt c ->
 exists R v last,snd (exitRear bare j e (b mod 4))=den R 0inf /\
 exitBand j e v /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Proof.
 intros k r e Rt w K E Alt Room Min Size Top Short Scale Carry Rows.
 destruct (depth_profile k z (d::ds) K ltac:(rewrite <-E;exact Alt)) as [Reg Width].
 pose proof (short_light _ _ _ _ _ _ Reg Width Short) as Light.
 destruct (restore_paid _ _ _ _ _ _ _ _ bare j c Scale Min Size Top Light Rows)
   as ((R & F) & v & Bs & dst & Low & Price & Ge & Run & Exit & Gap).
 specialize (Gap R (upperP k)). rewrite <-F in Gap.
 assert (B:exitBand j e v) by exact Price.
 exists R,v. unfold w,newRows. rewrite (change_token _ _ _ _ _ _ _ Short).
 destruct Exit as [(tail & Eq & D)|D].
 - rewrite Eq in Gap. replace v with (v+2-2) in Gap at 1 by lia.
   destruct (shift_room n (Fb1R (S n)) Q u x Bs (v+2) tail R _
     Room Carry Ge ltac:(lia) Gap) as (last & Path & A).
   rewrite D in Run. exists last. exact (conj F (conj B (conj (progress_trans _ _ _ _ Run Path) A))).
 - rewrite <- (lin3e13_turn.rs_tl0_rep v _) in Gap.
   destruct (shift_room_word n (Fb1R (S n)) Q u x Bs (repeat Tp (S v)) _ R _
      Room Carry Ge eq_refl Gap) as (last & Path & A).
   rewrite D in Run. exists last. exact (conj F (conj B (conj (progress_trans _ _ _ _ Run Path) A))).
Qed.
