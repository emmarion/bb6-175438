From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e223_place lin3e227_relay lin3e233_mark lin3e279_rows lin3e366_train lin3e41_tow lin3e514_deficit lin3e525_bridge lin3e526_join lin3e529_join lin3e540_touch lin3e549_bounds lin3e555_age lin3e582_flow lin3e582_path lin3e582_step lin3e615_cross lin3e617_path lin3e619_top lin3e91_chain lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e91_chain lin3e615_cross.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4.
From L3 Require Import lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e619_top lin3e549_bounds lin3e41_tow lin3e514_deficit lin3e540_touch lin3e555_age lin3e223_place lin3e526_join lin3e582_step lin3e582_path lin3e615_cross lin3e529_join lin3e279_rows lin3e366_train lin3e233_mark lin3e617_path lin3e525_bridge.
Local Open Scope nat_scope.
Local Opaque newRows clockAt dP.
Definition openRear n R D P g p e w Q dst :=
 let k:=level n in let r:=atDate k Q in
 exists d ds row ss,
 dP d=upperP k /\ shortPath d ds row ss r /\ scales3 (child_size (d::ds)) (p-2) /\
 e=sizeD (child_size (d::ds)) (p-2) /\
 callers D (upstairs k) (ageBase k) (List.tl (newRows (d::ds) (row::ss) r p)) P g 3 w /\
 atShort n (Fb1R (S n)) R Q (d::ds) (row::ss) dst.
From L3 Require Import lin3e582_flow lin3e227_relay.
Lemma relay_date k Q : atDate k Q=balanceAt k (20+8*Q) (3+2*Q).
Proof. reflexivity. Qed.
Lemma execute_rear n R D P g p e w c Q s z :
 freeAt n (Fb1R (S n)) R Q s c ->
 routeAt (upperP (level n)) (atDate (level n) Q) true p s false e z ->
 callers D (upstairs (level n)) (ageBase (level n)) (List.tl z) P g 3 w ->
 exists dst,c -[tm]->+ dst /\ openRear n R D P g p e w Q dst.
Proof.
 intros F T H.
 destruct (open_plan _ _ _ _ _ _ T) as (d & ds & row & ss & E & V & M & Eq & G & Eq2).
 rewrite Eq in F. rewrite Eq2 in H. pose proof V as S0. rewrite relay_date in S0.
 destruct (path_stop _ _ _ _ _ _ _ _ _ E S0 F) as (dst & Path & End).
 exists dst. split;[exact Path|]. exists d,ds,row,ss.
 exact (conj E (conj V (conj M (conj G (conj H End))))).
Qed.
Lemma touch_rear n R D P g p e w c Q :
 callDate (clockAt D 3-1)=Q ->
 waitingAt n (Fb1R (S n)) R D P g 2 p e w c ->
 exists dst,c -[tm]->+ dst /\ openRear n R D P g p e w Q dst.
Proof.
 intros Len (s & z & F & _ & T & H). subst Q.
 exact (execute_rear _ _ _ _ _ _ _ _ _ _ _ _ F T H).
Qed.
