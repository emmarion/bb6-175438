(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand.
From L3 Require Import landing e39_to_e311_floor e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e318_to_i23_rows e37_to_e127_toti
 e39_to_w48_pow e445_to_i49_final e516_to_e581_gate e573_to_e601_four e9_to_e16_pi.
From L3 Require lin3b1_jump lin3e105_skel lin3e93_sweep lin3e9_inv.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v15_empty.
Import lin3e9_unit lin3e38_sz lin3e227_upper lin3e525_tick lin3e9_inv lin3e93_sweep.
Lemma hold_cap P (G:N) a :
 RegSz P -> (64*p4 P+4<=Z.of_N G)%Z -> (0<=a<=AP P)%Z ->
 (Z.of_N (lin3e288_reserve.hold P G a)=Z.of_N G-4+4*a-(KR P+tollL P) /\
  Z.of_N G-4-64*p4 P<=Z.of_N (lin3e288_reserve.hold P G a)<=Z.of_N G)%Z.
Proof.
 intros R Lo [A0 A1]. destruct (lin3f54_fee.cost_band P R) as [[C0 C1] _].
 pose proof (KR_R P R) as K. pose proof (UK_R P R) as U'. pose proof (AP_R P R) as Ap.
 pose proof (L_A P R) as L. pose proof (n_A P R) as N.
 unfold lin3e288_reserve.hold,gz.
 revert Lo C0 C1 K U' Ap L N A0 A1.
 generalize (lin3d27_death.tollL P),(KR P),(AP P),(Z.of_N (lin3b1_jump.LpN P)),(4^Z.of_nat P)%Z,(p4 P),(Z.of_N G),(Z.of_nat P).
 intros u kr ap l x p g pp Lo C0 C1 K U' Ap L N A0 A1.
 rewrite Z2N.id by lia. split;lia.
Qed.
Lemma hold_res P (G:N) a :
 RegSz P -> (64*p4 P+4<=Z.of_N G)%Z -> (0<=a<=AP P)%Z ->
 lin3e105_skel.rN (lin3e288_reserve.hold P G a)=lin3e105_skel.rN G.
Proof.
 intros R Lo A. destruct (hold_cap P G a R Lo A) as [E _].
 destruct (lin3f54_fee.cost_band P R) as [_ Cm].
 apply Z.mod_divide in Cm;[|lia]. destruct Cm as [c Cm].
 unfold lin3e105_skel.rN. f_equal. apply N2Z.inj. rewrite !N2Z.inj_mod. change (Z.of_N 4) with 4%Z.
 rewrite E,Cm.
 replace (Z.of_N G-4+4*a-c*4)%Z with (Z.of_N G+(a-1-c)*4)%Z by ring.
 apply Z_mod_plus_full.
Qed.
End lin3v15_empty.

Module lin3e669_scan.
(* A ledger with h saved markers is rewritten with h+1 prices. Both
   scans use the first h. A short contact also lands the last price
   here, while a high contact takes it to the next smaller width. *)
Import lin3e9_unit lin3e41_tow lin3e525_tick lin3e570_row lin3e573_order lin3e594_prefix lin3e669_align lin3e530_ledger.
Local Opaque KR AP.
Lemma scan_prefix d r u h q :
 let P:=dP d in let a:=rowIn d r u in let rs:=saved d r u h in
 lin3e664_prefix.viable d r -> h<=u -> h<=q ->
 (forall i,i<q -> (dlo d<=valueAt d r u i<=AP P)%Z) ->
 (forall i,i<q -> (dlo d<=valueAt d r u i<=AP P)%Z -> Lands P (valueAt d r u i)) ->
 (forall v,(dlo d<=v<=AP P)%Z -> (32*Z.of_nat P+30<=KR P+4-3*v)%Z) /\
 Forall (fun v=>(dlo d<=v<=AP P)%Z) rs /\
 Forall (fun v=>(dlo d<=v<=AP P)%Z /\ Lands P v) (saved d r (S u) q).
Proof.
 intros P a rs V Hu Hq Now Land. pose proof V as (D & Reg & Cap & _).
 assert (Gap:forall v,(dlo d<=v<=AP P)%Z -> (32*Z.of_nat P+30<=KR P+4-3*v)%Z).
 { pose proof (proj2 (proj2 (lin3e40_lvg.wide_bounds P Reg))) as Min. intros v Hv. lia. }
 split;[exact Gap|]. split.
 - unfold rs,saved,ledger,tagged. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   split;[exact (floor_value d r (u-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (u-1) i u i D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _))
     (proj2 (Now i ltac:(lia)))).
 - unfold saved,ledger,tagged. replace (S u-1) with u by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   pose proof (Now i ltac:(lia)) as Bd. exact (conj Bd (Land i ltac:(lia) Bd)).
Qed.

Theorem scan_core d r u h :
 let P:=dP d in let a:=rowIn d r u in let rs:=saved d r u h in
 lin3e664_prefix.viable d r -> h<=u ->
 (forall i,i<=h -> (dlo d<=valueAt d r u i<=AP P)%Z -> Lands P (valueAt d r u i)) ->
 (valueAt d r u h<=AP P)%Z ->
 lin3e525_tick.shortScan P (dlo d) a rs.
Proof.
 intros P a rs V Hu Land X. pose proof V as (D & Reg & Cap & _).
 assert (Now:forall i,i<S h -> (dlo d<=valueAt d r u i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r u i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r u i u h D Cap ltac:(lia) Hu (le_n _) ltac:(lia)) X). }
 destruct (scan_prefix d r u h (S h) V Hu ltac:(lia) Now (fun i I=>Land i ltac:(lia)))
   as (_ & Old & New).
 split;[exact Reg|]. split;[exact (proj1 (proj2 (proj2 D)))|]. split;[exact Old|].
 unfold a,rs,rowIn,saved. rewrite rewrite_ledger by (exact (proj1 (proj2 D))||exact Hu). exact New.
Qed.
(* The markers before h can be walked if their prices are at most AP and land.
   Prices only grow, so the gaps of the last visit are then large enough. *)
Lemma walked_at d r u h : let P:=dP d in
 lin3e664_prefix.viable d r -> h<=u -> (forall i,i<h -> (dlo d<=valueAt d r u i<=AP P)%Z) ->
 (forall i,i<h -> Lands P (valueAt d r u i)) ->
 lin3e675_drop.walked P (rowIn d r u) (saved d r u h).
Proof.
 intros P V U Now Land. destruct (scan_prefix d r u h h V U (le_n _) Now (fun i I _=>Land i I)) as (Gap & Old & New).
 split;[eapply Forall_impl;[exact Gap|exact Old]|].
 unfold P. rewrite (proj2 (lin3e675_drop.saved_next d r u h (proj1 V) U)). exact (Forall_impl _ (fun a A=>proj2 A) New).
Qed.
End lin3e669_scan.
