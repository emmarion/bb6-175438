(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d31_to_e16_pi e106_to_e194_cut e17_to_f74_low e184_to_e227_upper e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e491_to_e706_join.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e541_phase.
Import lin3e20_zone lin3e41_tow lin3e281_clear lin3e525_tick lin3e299_loose lin3e539_unwind lin3e540_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e280_gap.coin lin3e271_full.train_cost
 lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast.
Definition digitR (v:lev) :=
 match v with
 | (_,None,None)=>0 | (_,Some _,None)=>1
 | (_,None,Some _)=>2 | (_,Some _,Some _)=>3
 end.
Fixpoint phaseSum (z:list lev) :=
 match z with []=>0 | v::t=>digitR v+4*phaseSum t end.
Lemma ordinary_sum P r z w :
 Rise P r z w -> phaseSum w=S (phaseSum z).
Proof.
 intro A. induction A.
 - reflexivity.
 - destruct b;reflexivity.
 - reflexivity.
 - change (0+4*phaseSum z'=S (3+4*phaseSum z)). lia.
Qed.
Lemma cleared_sum ds ss r y :
 phaseSum (zoneT ds (cleared ds ss r y) [])=0.
Proof.
 revert ss r. induction ds as [|d ds IH];intros [|s ss] r;try reflexivity.
 cbn [cleared zoneT phaseSum]. rewrite IH. reflexivity.
Qed.
Lemma refill_sum ds ss r y : phaseSum (refill ds ss r y)=0.
Proof.
 revert ss r. induction ds as [|d ds IH];intros [|s ss] r;try reflexivity.
 cbn [refill phaseSum]. rewrite IH. reflexivity.
Qed.
Definition rate P:=3*P+8.
Lemma rate_next P : rate (Pnx P)=rate P*4.
Proof. unfold rate,Pnx. lia. Qed.
Theorem fall_sum P ds ss r C x v :
 descend P ds ss r C x v ->
 rate P*S (phaseSum (zoneT ds ss [loose C v]))=2*rate C.
Proof.
 intro A. induction A.
 - change (rate (dP w)*2=2*rate (dP w)). lia.
 - rewrite rate_next in IHA.
   change (rate (dP w)*S (3+4*phaseSum (zoneT ds ss [loose C v]))=2*rate C).
   rewrite <-IHA. ring.
Qed.
End lin3e541_phase.

Module lin3e541_short.
Import lin3e20_zone lin3e41_tow lin3e279_rows lin3e526_stop lin3e541_phase.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e280_gap.coin lin3e271_full.train_cost
 lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast.
Theorem stop_sum d ds s ss r :
 stops d ds s ss r ->
 let z:=zoneT (d::ds) (s::ss) [] in let j:=child_size (d::ds) in
 3<=phaseSum z /\ rate (dP d)*S (phaseSum z)=3*j+5.
Proof.
 revert d s ss r. induction ds as [|a ds IH];
   intros d [[[rs G] [g|]] [gf|]] [|t ss] r H;try contradiction;try solve [destruct H as [_ F];contradiction].
 - change (3<=3 /\ rate (dP d)*4=3*S (Pnx (dP d))+5). unfold rate,Pnx. lia.
 - destruct H as (_ & E & D).
   destruct (IH a t ss _ D) as [_ J]. rewrite E,rate_next in J.
   set (u:=phaseSum (zoneT (a::ds) (t::ss) [])) in *.
   change (3<=3+4*u /\ rate (dP d)*S (3+4*u)=3*child_size (a::ds)+5).
   split;[lia|]. rewrite <-J. ring.
Qed.
End lin3e541_short.

Module lin3e542_height.
Import lin3e20_zone lin3e41_tow lin3e279_rows lin3e526_stop lin3e299_loose lin3e540_cross lin3e541_phase lin3e541_short.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e280_gap.coin lin3e271_full.train_cost
 lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast.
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
End lin3e542_height.
