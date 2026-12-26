From L3 Require lin3e20_zone lin3e279_rows lin3e299_loose lin3e41_tow lin3e526_stop lin3e540_cross lin3e541_phase lin3e541_short.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e279_rows lin3e526_stop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
From L3 Require Import lin3e299_loose.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e540_cross lin3e541_phase lin3e541_short.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition atDepth P d := Nat.iter d Pnx P.
Lemma at_succ P d : atDepth P (S d)=Pnx (atDepth P d).
Proof. reflexivity. Qed.
Lemma push_depth P d : atDepth (Pnx P) d=atDepth P (S d).
Proof. induction d as [|d H];[reflexivity|rewrite !at_succ,H;reflexivity]. Qed.
Lemma rate_at P d : rate (atDepth P d)=rate P*4^d.
Proof.
 induction d as [|d H];[change (rate P=rate P*1);lia|].
 rewrite at_succ,rate_next,H,Nat.pow_succ_r by lia. ring.
Qed.
Lemma depth_lt P d e : d<e -> Pnx (atDepth P d)<=atDepth P e.
Proof.
 intro H. induction H;[apply le_n|rewrite at_succ;unfold Pnx in *;lia].
Qed.
Theorem contact_size P ds ss r C x v :
 descend P ds ss r C x v ->
 C=atDepth P (length ds) /\
 S (phaseSum (zoneT ds ss [loose C v]))=2*4^length ds.
Proof.
 intro A. pose proof (fall_sum _ _ _ _ _ _ _ A) as U.
 assert (E:C=atDepth P (length ds)).
 { clear U. induction A;[reflexivity|]. rewrite IHA,push_depth. reflexivity. }
 split;[exact E|]. rewrite E in U |- *. rewrite rate_at in U.
 apply Nat.mul_cancel_l with (p:=rate P);[unfold rate;lia|]. rewrite U. ring.
Qed.
Theorem stop_size d ds s ss r :
 stops d ds s ss r ->
 child_size (d::ds)=S (atDepth (dP d) (S (length ds))) /\
 S (phaseSum (zoneT (d::ds) (s::ss) []))=4^S (length ds).
Proof.
 intro A. pose proof (proj2 (stop_sum _ _ _ _ _ A)) as U.
 assert (E:child_size (d::ds)=S (atDepth (dP d) (S (length ds)))).
 { clear U. revert d s ss r A. induction ds as [|a ds IH];
   intros d [[[rs G] [g|]] [gf|]] [|t ss] r H;try contradiction;
     try solve [destruct H as [_ F];contradiction].
   - reflexivity.
   - destruct H as (_ & E & D). change (child_size (a::ds)=S (atDepth (dP d) (S (length (a::ds))))).
     rewrite (IH _ _ _ _ D),E,push_depth. reflexivity. }
 split;[exact E|].
 apply Nat.mul_cancel_l with (p:=rate (dP d));[unfold rate;lia|].
 rewrite U,E,<-rate_at. unfold rate. lia.
Qed.
