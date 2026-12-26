From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e502_date lin3e525_bridge lin3e526_left lin3e526_path lin3e527_guard lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e223_cycle lin3e227_relay lin3e228_loop lin3e368_origin lin3e369_depth lin3e36_res lin3e525_relay lin3e96_ind lin3e610_place lin3e610_mature.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem shift_all_word n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=20+8*Q+8 in let u:=S (S (3+2*Q)) in
 resetRoom ka Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeft n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAt n Fb Rt (S Q) z dst.
Proof.
 intros ka b u D C G V Gap.
 destruct (reset_gate n Q D) as (W & Count & Gate).
 destruct D as [K H]. fold ka in K,H.
 rewrite stripe_left by (fold ka;lia).
 replace (20+8*Q+16) with (20+8*Q+8+8) by lia.
 pose proof (shift_return_word n Fb b u s m Bs ts r _ ltac:(unfold ka in K;lia)
   ltac:(unfold b,u;lia) W Count Gate C V G Gap) as Move.
 destruct Move as (A & s1 & w & Valid & Paid & Path).
 eexists. split;[exact Path|].
 unfold freeAt. fold ka.
 destruct (S Q <? first_date ka) eqn:J.
 - replace (20+8*S Q) with b by (unfold b;lia).
   replace (3+2*S Q) with u by (unfold u;lia).
   split;[exact A|exists s1,w;auto].
 - apply Nat.ltb_ge in J. apply mature_at;[exact K|exact J|fold ka;lia| |].
   all: replace (20+8*S Q) with b by (unfold b;lia);
        replace (3+2*S Q) with u by (unfold u;lia).
   + split;[exact A|exists s1,w;auto].
   + exists s,m. exact C.
Qed.
Theorem shift_room_word n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=20+8*Q+8 in let u:=S (S (3+2*Q)) in
 roomAt n Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeft n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAt n Fb Rt (S Q) z dst.
Proof.
 intros ka b u D C G V Gap.
 destruct (lt_dec Q (first_date ka)) as [Early|Late].
 - assert (Range:resetRoom ka Q).
   { pose proof (Nat.Div0.mul_div_le (ka-12) 8) as B.
     change (8*first_date ka<=ka-12) in B. unfold resetRoom. lia. }
   exact (shift_all_word n Fb Q s m Bs ts r Rt z Range C G V Gap).
 - assert (L:first_date ka<=Q) by lia.
   destruct D as [Count M].
   set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
   assert (H:i0K ka+4<=firstIndex false k).
   { apply correct_date in L. unfold firstIndex,origin,k,i0K.
     pose proof (Nat.Div0.mul_div_le ka 2). lia. }
   assert (Id:relayIndex false k i) by (unfold relayIndex,i,firstIndex,k,origin;lia).
   assert (W:window ka i t 2) by exact (conj (current_range ka Q L) (conj (le_n _) M)).
   pose proof (window_both _ _ _ _ _ _ H Id W) as F.
   pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W) as Ch.
   pose proof (proj1 (Ch 1 ltac:(lia))) as A. pose proof (proj1 (Ch 2 ltac:(lia))) as B.
   replace (i+8*1) with b in A by (unfold b;lia).
   replace (t+2*1) with u in A by (unfold u;lia).
   replace (i+8*2) with (nextEight b) in B by (unfold nextEight,b;lia).
   replace (t+2*2) with (twoExtra u) in B by (unfold twoExtra,u;lia).
   unfold freeLeft,freeAt. fold ka i t k.
   rewrite (proj2 (Nat.ltb_ge _ _) L),(proj2 (Nat.ltb_ge (S Q) (first_date ka)) ltac:(lia)).
   unfold mature. replace (18+4*S Q) with (fourMore k) in Count |- * by (unfold fourMore,k;lia).
   replace (20+8*S Q) with b by (unfold b,i;lia).
   replace (3+2*S Q) with u by (unfold u,t;lia).
   exact (lift_saved_word n false k _ b u (Lres (S n) Fb) r s m ts Bs _
     H ltac:(unfold relayIndex in Id;unfold b;lia) Count F (le_n _) A B C V G Gap).
Qed.
