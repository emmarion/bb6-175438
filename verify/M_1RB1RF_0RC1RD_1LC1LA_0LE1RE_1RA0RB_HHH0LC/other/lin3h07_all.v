From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e368_origin lin3e527_guard lin3h05_origin lin3e610_shift lin3h07_shift lin3h07_young.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma pairs_true Q : pairsO true Q=16+4*Q. Proof. reflexivity. Qed.
Lemma index_true Q : indexO true Q=17+8*Q. Proof. reflexivity. Qed.
Lemma count_true Q : countO true Q=2+2*Q. Proof. reflexivity. Qed.
Lemma mature_true n Fb Q r c : matureO true n Fb Q r c=matureT n Fb Q r c.
Proof. unfold matureO,matureT. rewrite pairs_true,index_true,count_true. reflexivity. Qed.
Lemma free_true n Fb R Q z c : freeAtO true n Fb R Q z c=freeAtT n Fb R Q z c.
Proof.
 unfold freeAtO,freeAtT,first_dateT. cbv zeta. rewrite index_true,count_true,mature_true. reflexivity.
Qed.
Lemma left_true n Fb Q : freeLeftO true n Fb Q=freeLeftT n Fb Q.
Proof.
 unfold freeLeftO,freeLeftT,first_dateT. cbv zeta. rewrite index_true,count_true,pairs_true. reflexivity.
Qed.
Definition resetRoomO o ka Q := 20<=ka /\ pairsO o Q+origin o<=2*ka /\ origin o<=Q.
Lemma reset_regular ka Q : resetRoomO false ka Q <-> resetRoom ka Q.
Proof. unfold resetRoomO,resetRoom. rewrite pairs_regular. cbn [origin]. lia. Qed.
Theorem shift_allO o n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 resetRoomO o ka Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 destruct o;cbv zeta.
 - rewrite index_true,count_true,left_true. intros D C G V Gap.
   assert (D2:resetRoomT (level n) Q)
     by (unfold resetRoomO in D;rewrite pairs_true in D;cbn [origin] in D;unfold resetRoomT;lia).
   destruct (shift_allT n Fb Q s m Bs ts r Rt z D2 C G V Gap) as (dst & Run & F).
   exists dst. rewrite free_true. exact (conj Run F).
 - rewrite index_regular,count_regular,left_regular. intros D C G V Gap.
   destruct (shift_all_word n Fb Q s m Bs ts r Rt z (proj1 (reset_regular _ _) D) C G V Gap)
     as (dst & Run & F).
   exists dst. rewrite free_regular. exact (conj Run F).
Qed.
Theorem shift_roomO o n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 (Q<first_dateO o ka -> origin o<=Q) ->
 roomAtO o n Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 intros ka b u E D C G V Gap.
 destruct (lt_dec Q (first_dateO o ka)) as [Early|Late].
 - assert (Range:resetRoomO o ka Q).
   { specialize (E Early). unfold first_dateO in Early.
     pose proof (Nat.Div0.mul_div_le (2*origin o+(ka-12)) 8) as B.
     unfold resetRoomO,pairsO. destruct o;cbn [origin] in *;lia. }
   exact (shift_allO o n Fb Q s m Bs ts r Rt z Range C G V Gap).
 - exact (shift_matureO o n Fb Q s m Bs ts r Rt z ltac:(fold ka;lia) D C G V Gap).
Qed.
