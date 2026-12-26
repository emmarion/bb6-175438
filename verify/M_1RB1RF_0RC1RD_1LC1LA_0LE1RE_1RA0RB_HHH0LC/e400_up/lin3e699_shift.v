From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e502_date lin3e525_bridge lin3e526_path lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e223_cycle lin3e227_relay lin3e368_origin lin3e36_res lin3e96_ind lin3e610_mature.
Import ListNotations.
From L3 Require Import lin3e445_root lin3e699_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem shift_root n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=20+8*Q+8 in let u:=S (S (3+2*Q)) in
 first_date ka<=Q -> root_budget n false 2 Q -> gates ka b u -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeft n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAt n Fb Rt (S Q) z dst.
Proof.
 intros ka b u L [Count [F B]] A C G V Gap.
 rewrite (proj1 (indices Q)) in F.
 rewrite (proj1 (indices (Q+1))), Nat.add_1_r in Count.
 destruct (indices (Q+2)) as (_ & Ix & It). rewrite Ix,It in B.
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
   assert (H:i0K ka+4<=firstIndex false k).
   { apply correct_date in L. unfold firstIndex,origin,k,i0K.
     pose proof (Nat.Div0.mul_div_le ka 2). lia. }
   assert (Id:relayIndex false k i) by (unfold relayIndex,i,firstIndex,k,origin;lia).
   replace (20+8*(Q+2)) with (nextEight b) in B by (unfold nextEight,b,i;lia).
   replace (3+2*(Q+2)) with (twoExtra u) in B by (unfold twoExtra,u,t;lia).
   unfold freeLeft,freeAt. fold ka i t k.
   rewrite (proj2 (Nat.ltb_ge _ _) L),(proj2 (Nat.ltb_ge (S Q) (first_date ka)) ltac:(lia)).
   unfold mature. replace (18+4*S Q) with (fourMore k) in Count |- * by (unfold fourMore,k;lia).
   replace (20+8*S Q) with b by (unfold b,i;lia).
   replace (3+2*S Q) with u by (unfold u,t;lia).
   exact (lift_saved_word n false k _ b u (Lres (S n) Fb) r s m ts Bs _
     H ltac:(unfold relayIndex in Id;unfold b;lia) Count F (le_n _) A B C V G Gap).
Qed.
