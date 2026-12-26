From BusyCoq Require BB62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_eight lin3e223_place lin3e223_return lin3e224_rear lin3e227_relay lin3e360_open lin3e368_origin lin3e369_relay lin3e494_front lin3e500_amount lin3e502_date lin3e502_tower lin3e504_shape lin3e505_clock lin3e510_open lin3e525_tick lin3e525_young lin3e96_ind lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e502_date lin3e227_relay.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e504_shape lin3e369_relay lin3e368_origin lin3e221_loop lin3e137_cnt lin3e96_ind lin3e505_clock lin3e502_tower lin3e500_amount lin3e221_blocks lin3e223_eight lin3e224_rear lin3e360_open.
Local Open Scope nat_scope.
Local Opaque balanceAt.
From L3 Require Import lin3e510_open.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due.
From L3 Require Import lin3e494_front.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque upperP balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e504_age.aged lin3e504_hist.due upperP.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent upperP.
From L3 Require Import lin3e525_tick lin3e525_young lin3e500_amount lin3e223_return.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Definition mature n Fb Q r c :=
 RelayAt n false (18+4*Q) (20+8*Q) (3+2*Q) (Lres (S n) Fb) r c.
Definition freeAt n Fb R Q z c :=
 let ka:=level n in let r:=denZ (upperP ka) z R in
 if Q <? first_date ka then young n Fb (20+8*Q) (3+2*Q) r c
 else mature n Fb Q r c.
Lemma mature_at n Fb Q r c :
 let ka:=level n in 20<=ka -> first_date ka<=Q -> 2*Q<=ka+2 ->
 young n Fb (20+8*Q) (3+2*Q) r c ->
 (exists s m, carryData ka (20+8*Q) (3+2*Q) s m) ->
 mature n Fb Q r c.
Proof.
 intros ka K D H (A & u & x & C & V & P) (s & m & E).
 destruct (date_gates n Q K H D) as (I & L & S0' & G & G1).
 pose proof (lin3e505_clock.lower_room n Q K D H) as F.
 set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (b:=i+8) in *.
 assert (T:stripe ka (b+6) (S (S (S (S t))))=blocks ka (b+6) (S (S (S (S t))))).
 { unfold relayIndex in S0'. fold ka in I,F. eapply stripe_blocks;[lia|unfold b;lia|exact F|].
   unfold b,pairBase. lia. }
 assert (X:from_index (S n) Fb (i+16)=
    restAt ka false (cntA (S n) false) (18+4*Q) (Lres (S n) Fb)).
 { unfold from_index,restAt. replace (i+16) with (firstIndex false (18+4*Q)) by exact (eq_sym S0').
   unfold firstIndex,lin3e368_origin.origin. rewrite Nat.add_0_r. reflexivity. }
 assert (Y:saved_gap ka i t=newGap ka b (S (S t)) s m).
 { unfold saved_gap,newGap,upperReturn. rewrite (saved_exact ka i t s m ltac:(lia)
     ltac:(unfold i,t;lia) E). reflexivity. }
 fold ka in P. rewrite T,X,Y in P.
 refine (conj I (conj L (conj S0' (conj G (conj G1 _))))).
 exists s,m,u,x. exact (conj E (conj C P)).
Qed.
Theorem before_class n Fb R Q z z' c :
 let ka:=level n in Q<first_date ka ->
 freeAt n Fb R Q z c -> Rise (upperP ka) (balanceAt ka (20+8*Q) (3+2*Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (S Q) z' dst.
Proof.
 intros ka D H T. unfold freeAt in *. fold ka in H |- *.
 rewrite (proj2 (Nat.ltb_lt _ _) D) in H.
 pose proof (Nat.Div0.mul_div_le (ka-12) 8) as V. change (8*first_date ka<=ka-12) in V.
 assert (K:20<=ka) by lia.
 assert (N:20+8*Q+8+16<=cntA (S n) false).
 { pose proof (kL_ge (S n)). unfold cntA. unfold ka,level in *. destruct (Nat.even (S n));lia. }
 destruct (young_move n Fb c (20+8*Q) (3+2*Q) z z' R ltac:(fold ka;lia) ltac:(lia)
    ltac:(fold ka;lia) N (all_lower ka K Q D) H
    (fun X=>ltac:(pose proof (rise_sound _ _ _ _ T (Z.of_N X)) as W;rewrite N2Z.id in W;exact W)))
    as (dst & P & A & B).
 exists dst. split;[exact P|].
 replace (20+8*S Q) with (20+8*Q+8) by lia.
 replace (3+2*S Q) with (S (S (3+2*Q))) by lia.
 destruct (S Q <? first_date ka) eqn:J;[exact A|]. apply Nat.ltb_ge in J.
 apply mature_at;[exact K|exact J|fold ka;lia| |].
 all: replace (20+8*S Q) with (20+8*Q+8) by lia;
      replace (3+2*S Q) with (S (S (3+2*Q))) by lia;assumption.
Qed.
