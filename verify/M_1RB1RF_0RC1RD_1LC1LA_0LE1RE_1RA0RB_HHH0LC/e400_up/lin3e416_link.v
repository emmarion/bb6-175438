From BusyCoq Require BB62.
From L3 Require lin3e15_ucls lin3e257_jump lin3e259_shape lin3e267_class lin3e273_local lin3e27_geo lin3e302_rise lin3e305_room lin3e34_tr lin3e38_up lin3e391_top lin3e392_tune lin3e39_cyc lin3e40_w4 lin3e412_range lin3e413_row lin3e415_join lin3e416_bits lin3e416_markers lin3e416_yield lin3e41_tow lin3e92_crossz lin3e9_inv.
From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e41_tow lin3e34_tr lin3e9_inv.
Import ListNotations.
From L3 Require Import lin3e305_room lin3e267_class lin3e40_w4 lin3e92_crossz lin3e15_ucls lin3e415_join lin3e302_rise lin3e38_up lin3e257_jump lin3e273_local lin3e391_top lin3e412_range lin3e413_row lin3e259_shape lin3e416_markers lin3e416_yield lin3e416_bits lin3e39_cyc lin3e392_tune.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma marker_weight d r n y :
 1<=dlo d -> top_budget d r (cleared (S n) y) 4 ->
 exists u,1<=u /\ aligned_end (dlam d) (dkap d) r n u.
Proof.
 intros Pos (_ & _ & s & Eq & T & F). set (rs:=rsOf s) in *.
 assert (M:length rs=S n) by (unfold rs;rewrite <-marker_brief,Eq;reflexivity).
 assert (Ne:rs<>[]) by (intro E;rewrite E in M;discriminate).
 destruct T as ((_ & Range & Geo & _) & _).
 exists (last rs 0). split.
 - pose proof (Forall_last_ne (fun x=>dlo d<=x<=dM d) 0 rs Range Ne) as A. lia.
 - pose proof (geometry (dlam d) (dkap d) r rs Ne Geo
     (lin3e39_cyc.first_hd _ _ _ _ _ r rs Ne F)) as H.
   rewrite M in H. replace (S n-1)%nat with n in H by lia. exact H.
Qed.
Definition marker_bits ka m := 64*Z.of_nat m+(2*Z.of_nat (ka+11)+2).
Lemma top_digits ka l k r n u :
 valuation l 64 -> aligned_end l k r n u ->
 (2^marker_bits ka (S n)|vL l k r) ->
 (mZ (ka+11)|vL l k u).
Proof.
 intros L A H. rewrite mZ_2. unfold marker_bits in H.
 exact (remove_cost _ _ (vL l k u) (muL l^Z.of_nat n*vL l k r) (2*Z.of_nat (ka+11)+2) (power_cost _ _ (Z.of_nat (S n)) L ltac:(lia))
   ltac:(lia) (Z.divide_mul_r _ _ _ H) A).
Qed.
Local Opaque vL lin3e39_inst.lamT jumpR payable lin3e261_pay.payment.
Theorem marked_link ka w r n y :
 let d:=tuned ka w in let e:=d5K ka (ka+11) (ka+12) 3 in
 let top:=cleared (S n) y in let z:=jumpR d r top 3 in
 (3<=ka)%nat -> top_budget d r top 4 ->
 (2^marker_bits ka (S n)|vL (dlam d) (dkap d) r) ->
 payable d (fst z) (snd z) ->
 joins_next d e (fst z) (snd z).
Proof.
 intros d e top z K H Bits Pay.
 assert (Lo:1<=dlo d) by (change (1<=lo4K ka);unfold lo4K,RloG;lia).
 destruct (marker_weight d r n y Lo H) as (u & U & A).
 pose proof (top_digits ka _ _ _ _ _ (multiplier_cost 2) A Bits) as M.
 destruct (jump_yield d r n y u (lvg4_K ka K) (kap_all ka 2 K) U A Pay)
   as (L & Eq & X).
 unfold joins_next. fold top z in X. rewrite X.
 exact (fifth_link ka (ka+9) (ka+10) w (ka+11) (ka+12) 3 u _ K U M Eq L).
Qed.
