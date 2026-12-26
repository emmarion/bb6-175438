From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e360_open lin3e137_cnt lin3e221_blocks.
Import ListNotations.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e224_rear lin3e526_path lin3e9_inv lin3e9_ret lin3r_round lin3w_wipe lin3e227_relay lin3e228_loop lin3e368_origin lin3e369_depth lin3e36_res lin3e96_ind lin3e610_mature lin3e494_front lin3h05_origin.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition freeLeftO o n Fb Q :=
 let ka:=level n in let i:=indexO o Q in let t:=countO o Q in
 let b:=i+8+6 in let a:=S (S (S (S t))) in
 if Q <? first_dateO o ka then ls (from_index (S n) Fb (i+16)) (btoks (stripe ka b a))
 else ls (restAt ka o (cntA (S n) o) (pairsO o Q) (Lres (S n) Fb)) (btoks (blocks ka b a)).
Lemma left_regular n Fb Q : freeLeftO false n Fb Q=freeLeft n Fb Q.
Proof.
 unfold freeLeftO,freeLeft. cbv zeta.
 rewrite first_regular,index_regular,count_regular,pairs_regular. reflexivity.
Qed.
Theorem shift_matureO o n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 first_dateO o ka<=Q ->
 roomAtO o n Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 intros ka b u L D C G V Gap.
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct D as [Count M].
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 pose proof (on_line o Q) as Ln.
 set (i:=indexO o Q) in *. set (t:=countO o Q) in *. set (k:=pairsO o Q) in *.
 assert (H:i0K ka+4<=firstIndex o k).
 { apply correct_dateO in L. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 assert (W:window ka i t 2) by exact (conj (current_rangeO o ka Q L) (conj (le_n _) M)).
 pose proof (window_both _ _ _ _ _ _ H Id W) as F.
 pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W) as Ch.
 pose proof (proj1 (Ch 1 ltac:(lia))) as A. pose proof (proj1 (Ch 2 ltac:(lia))) as B.
 replace (i+8*1) with b in A by (unfold b;lia).
 replace (t+2*1) with u in A by (unfold u;lia).
 replace (i+8*2) with (nextEight b) in B by (unfold nextEight,b;lia).
 replace (t+2*2) with (twoExtra u) in B by (unfold twoExtra,u;lia).
 unfold freeLeftO. fold ka i t k.
 rewrite (proj2 (Nat.ltb_ge _ _) L).
 assert (L1:first_dateO o (level n)<=S Q) by (fold ka;lia).
 replace (S (S (S (S t)))) with (twoExtra u) by (unfold u,twoExtra;lia).
 replace (i+8+6) with (b+6) by (unfold b;lia).
 rewrite Nk in Count.
 destruct (lift_saved_word n o k _ b u (Lres (S n) Fb) r s m ts Bs _
   H ltac:(unfold relayIndex in Id;unfold b;lia) Count F (le_n _) A B C V G Gap) as (dst & Run & Rel).
 exists dst. split;[exact Run|].
 rewrite (free_mature o n Fb Rt (S Q) z dst L1).
 unfold matureO. rewrite Nk,Ni,Nt. fold i t k. fold ka.
 replace (nextEight i) with b by (unfold b,nextEight;lia).
 replace (twoExtra t) with u by (unfold u,twoExtra;lia).
 exact Rel.
Qed.
