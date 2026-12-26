From L3 Require lin3b1_jump lin3e105_skel lin3e111_marg lin3e20_zone lin3e227_upper lin3e257_budget lin3e288_reserve lin3e297_threshold lin3e38_sz lin3e41_tow lin3e42_fast lin3e525_tick lin3e565_seed lin3e565_tail lin3e566_core lin3e570_block lin3e570_row lin3e707_cost lin3e714_train lin3e715_saved lin3e722_price lin3e729_caller lin3e736_bare lin3e767_fund lin3e93_sweep lin3e9_inv lin3e9_unit lin3f27_link lin3f31_pair lin3f31_ten.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e38_sz lin3e41_tow lin3e105_skel lin3e111_marg lin3e227_upper lin3e525_tick lin3e707_cost lin3e714_train lin3e715_saved lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e715_saved lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e42_fast lin3e722_price lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
From L3 Require Import lin3e42_fast lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_block lin3e714_train lin3e722_price lin3e736_bare lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
From L3 Require Import lin3e257_budget lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e525_tick lin3b1_jump lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e707_cost lin3e714_train lin3e715_saved lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e111_marg lin3e105_skel lin3e257_budget lin3e729_caller lin3f27_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
From L3 Require Import lin3f27_link lin3f31_pair lin3f31_ten lin3e38_sz lin3e297_threshold lin3e288_reserve lin3e767_fund lin3e736_bare lin3e570_block lin3e722_price lin3e707_cost.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Definition feeOK2 P y :=
 (forall q,q<=limit P -> (BQ q<=Z.of_N y)%Z) /\ (Z.of_N y<=64*p4 (Pnx P))%Z /\ rN y=3.
Lemma cost_band P : RegSz P -> (0<=KR P+tollL P<=64*p4 P /\ (KR P+tollL P) mod 4=0)%Z.
Proof.
 intro R. pose proof (costs_positive P R) as [A B].
 pose proof (KR_R P R) as K. pose proof (UK_R P R) as U. pose proof (L_A P R) as L.
 pose proof (n_A P R) as N. unfold tollL. rewrite p4_eq. split;[lia|]. rewrite K,U.
 replace (24*Z.of_N (LpN P)-9*Z.of_nat P-4+(8*Z.of_N (LpN P)-3*Z.of_nat P-4))%Z
  with (4*(8*Z.of_N (LpN P)-3*Z.of_nat P-2))%Z by ring.
 rewrite Z.mul_comm. apply Z_mod_mult.
Qed.
Lemma next_scale P : (4096*p4 P<=p4 (Pnx P))%Z.
Proof.
 pose proof (p4_le (P+6) (Pnx P) ltac:(unfold Pnx;lia)) as H.
 rewrite !p4_eq in *. rewrite Nat2Z.inj_add,Z.pow_add_r in H by lia.
 change (4^Z.of_nat 6)%Z with 4096%Z in H. lia.
Qed.
Lemma hold_value P G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z ->
 (Z.of_N (hold P G a)=Z.of_N G-4+4*a-(KR P+tollL P) /\
  Z.of_N G-4-64*p4 P<=Z.of_N (hold P G a)<=Z.of_N G)%Z.
Proof.
 intros R [[Lo Hi] _] A0 A1. destruct (cost_band P R) as [[C0 C1] _].
 pose proof (next_scale P) as S4. pose proof (big_price P ltac:(pose proof (proj1 R);lia)) as B.
 pose proof (KR_R P R) as K. pose proof (L_A P R) as L. pose proof (n_A P R) as N.
 pose proof (costs_positive P R) as [_ T0].
 unfold hold,gz. rewrite Z2N.id by lia. rewrite p4_eq in *. split;lia.
Qed.
Theorem hold_fee P G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z ->
 feeOK2 P (hold P G a) /\ (64*p4 P<Z.of_N (hold P G a))%Z.
Proof.
 intros R T A0 A1. destruct (hold_value P G a R T A0 A1) as [E [Lo Hi]].
 destruct T as [[G0 G1] Gr]. destruct (cost_band P R) as [_ Cm].
 pose proof (next_scale P) as S4. pose proof (proj1 R) as L976.
 pose proof (big_price P ltac:(lia)) as B.
 split;[split;[|split]|].
 - intros q Q. pose proof (small_cost P q ltac:(lia) ltac:(unfold limit in Q;lia)). lia.
 - lia.
 - apply Nat2Z.inj. unfold rN in *. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z.
   apply (f_equal Z.of_nat) in Gr. rewrite N_nat_Z,N2Z.inj_mod in Gr. change (Z.of_N 4) with 4%Z in Gr.
   rewrite E. change (Z.of_nat 3) with 3%Z in *.
   replace (Z.of_N G-4+4*a-(KR P+tollL P))%Z with (Z.of_N G+(-(KR P+tollL P))+(a-1)*4)%Z by ring.
   rewrite Z_mod_plus_full. rewrite Z.add_mod,Gr by lia.
   rewrite (Z.mod_opp_l_z _ 4) by (lia||exact Cm). reflexivity.
 - lia.
Qed.
Theorem hold_refuted P G a :
 RegSz P -> taggedGap (Pnx P) G -> (0<=a)%Z -> (4*a<=4^Z.of_nat P)%Z -> ~feeOK P (hold P G a).
Proof.
 intros R T A0 A1 F. pose proof (proj2 (hold_fee P G a R T A0 A1)) as Big.
 destruct (F 0 ltac:(unfold limit;lia)) as [[_ U] _]. lia.
Qed.
Definition botGuard2 P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | Some y,None => fr<>FV /\ G=sixGap P /\ feeOK2 P y
 | _,_ => botGuard1 P fr v
 end.
Theorem phase_one_guard d r y fr :
 let P:=dP d in let j:=thirdLength y in
 RegA P -> P mod 4=0 -> (2<=dlam d)%Z -> y=S (thirdDate j) ->
 (forall i,localDate j<i<=localDate j+4 -> earlyPrice P (rowPrice d r i)) ->
 (fr<>FV -> botGuard2 P fr (returnFields d r y)) /\ ~botGuard1 P fr (returnFields d r y).
Proof.
 intros P j R D Lm Y Pay.
 pose proof (gap_reserve d r (localDate j) R D ltac:(intros i I;apply Pay;lia)) as T.
 rewrite (kept_gap d r j Lm) in T. fold P in T.
 destruct (Pay (thirdDate j) ltac:(unfold thirdDate,localDate;lia)) as (X0 & X1 & _).
 rewrite (phase_one d r y Y). fold j. unfold slotFee. fold j P.
 split.
 - intro J. cbn. split;[exact J|]. split;[reflexivity|].
   exact (proj1 (hold_fee P _ _ (proj1 R) T X0 X1)).
 - cbn. intros (_ & _ & F). exact (hold_refuted P _ _ (proj1 R) T X0 X1 F).
Qed.
From L3 Require Import lin3e42_fast lin3e93_sweep.
Local Open Scope nat_scope.
