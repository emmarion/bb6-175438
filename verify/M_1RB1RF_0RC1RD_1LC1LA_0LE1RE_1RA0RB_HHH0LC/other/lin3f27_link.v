From L3 Require lin3e0_fastphi lin3e105_skel lin3e111_marg lin3e17_val lin3e20_zone lin3e227_upper lin3e257_budget lin3e41_tow lin3e51_sweepv lin3e51_wakef lin3e525_tick lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e715_saved lin3e716_iter lin3e717_paid lin3e729_slots lin3e766_roll lin3e93_sweep lin3e9_unit lin3f10_guard lin3f16_older lin3f17_item lin3f17_row.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e9_unit lin3e17_val lin3e20_zone lin3e41_tow lin3e51_sweepv lin3e105_skel lin3e111_marg lin3e227_upper lin3e525_tick lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e715_saved lin3e717_paid lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3f16_older lin3f17_item lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e717_paid lin3e715_saved lin3f17_item lin3f17_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e51_wakef lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
From L3 Require Import lin3e714_step lin3e714_train lin3e729_slots lin3f16_older lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
From L3 Require Import lin3e257_budget lin3e105_skel lin3e766_roll lin3e729_slots lin3f17_item lin3f17_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Inductive front := FE | F1 | FV.
Definition fK fr := match fr with FE=>KE | F1=>K1 | FV=>KV end.
Definition fH fr := match fr with F1=>1 | _=>0 end.
Definition frontAt mg P fr q s := margin mg (p4 P) (fK fr) (fH fr) q 3 s.
Definition afterGaps fr n := match fr with FV=>match n with 0=>FV | S _=>FE end | _=>fr end.
Definition gapAdj fr n := match fr with FV=>match n with 0=>0 | S _=>1 end | _=>0 end.
Lemma gaps_front mg P fr gs q s :
 (1<=mg)%Z -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 frontAt mg P fr q s ->
 exists e,vtrain s gs=Some e /\
  frontAt mg P (afterGaps fr (length gs)) (q+length gs-gapAdj fr (length gs)) e.
Proof.
 intros R L T Q Lim H. unfold frontAt in *.
 destruct fr;cbn [fK fH afterGaps gapAdj] in *.
 - destruct (tagged_train mg P KE 0 gs R L ltac:(discriminate) T q s Q Lim H) as (e & E & M).
   exists e. rewrite Nat.sub_0_r. exact (conj E M).
 - destruct (tagged_train mg P K1 1 gs R L ltac:(discriminate) T q s Q Lim H) as (e & E & M).
   exists e. rewrite Nat.sub_0_r. exact (conj E M).
 - destruct T as [|g gs G0 T];cbn [length] in *.
   + exists s. replace (q+0-0) with q by lia. split;[reflexivity|exact H].
   + destruct (rejoin_h mg P 0 q s g R L ltac:(lia) H G0) as (v & X0 & V0).
     destruct (tagged_train mg P KE 0 gs R L ltac:(discriminate) T q v Q ltac:(lia) V0) as (e & X & W).
     exists e. cbn [vtrain]. rewrite X0. split;[exact X|].
     replace (q+S (length gs)-1) with (q+length gs) by lia. exact W.
Qed.
Definition bigGap P G :=
 (forall q,q<=limit (2*P+1) -> (BQ q<=Z.of_N G)%Z) /\ (Z.of_N G<=64*p4 (2*P+4))%Z /\ rN G=1.
Definition wordOK P g :=
 let p:=2*P+3 in
 bchk p g=true /\ (forall q,q<=limit (2*P+1) -> (BQ q<=Z.of_N (g-bneed p))%Z) /\
 (Z.of_N (g-bneed p)<=64*p4 (Pnx P))%Z /\ rN (g-bneed p)=3.
Definition feeOK P y := forall q,q<=limit P -> endBounds P q y.
Lemma p4_nonneg a : (0<=p4 a)%Z.
Proof. rewrite p4_eq. apply Z.pow_nonneg. lia. Qed.
Lemma limit_mono a b : a<=b -> limit a<=limit b.
Proof. intro H. unfold limit. apply Nat.pow_le_mono_l. lia. Qed.
Lemma bottom_unit mg P fr y q s :
 (1<=mg)%Z -> 128<=P -> fr<>FV -> feeOK P y -> 64<=q -> q+P+4<=limit P ->
 frontAt mg P fr q s ->
 exists e,vobj s (OA (sixGap P::dtsN P) y)=Some e /\
  frontAt mg P (match fr with FE=>FV | _=>FE end) (q+P+4) e.
Proof.
 intros R L J Fee Q Lim H. unfold frontAt in *.
 assert (Jk:fK fr<>KV) by (destruct fr;try discriminate;congruence).
 destruct (lin3f17_item.paid_train mg (fK fr) (fH fr) R Jk P q s L Q ltac:(lia) H) as (a & Tr & Va).
 unfold lin3f17_item.creditG in Va.
 destruct (Fee (q+P+1) ltac:(lia)) as ([A B] & Rs).
 replace (q+P+4) with (3+(q+P+1)) by lia.
 destruct fr;cbn [fK fH] in *;[| |congruence].
 - destruct (lin3e714_step.bank_end mg (p4 P) KE 0 (q+P+1) a y KV 0 (3+(q+P+1)) R
     (lin3e707_cost.small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia))
     (big_price _ L) ltac:(lia) ltac:(discriminate) Va A B eq_refl) as (u & F & V).
   rewrite Rs in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V).
 - destruct (lin3e714_step.bank_end mg (p4 P) K1 1 (q+P+1) a y KE 0 (3+(q+P+1)) R
     (lin3e707_cost.small_cost P (q+P+1) L ltac:(unfold limit in Lim;lia))
     (big_price _ L) ltac:(lia) ltac:(discriminate) Va A B eq_refl) as (u & F & V).
   rewrite Rs in V. exists u. cbn [vobj]. rewrite Tr. exact (conj F V).
Qed.
Lemma lift_cost r a n : rOK r -> a+35<=n -> (r*(r+1)*(256*p4 a)<=2*p4 n)%Z.
Proof.
 intros (R0 & R1) L.
 replace n with (a+(n-a)) by lia. rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia.
 set (A:=(4^Z.of_nat a)%Z). set (B:=(4^Z.of_nat (n-a))%Z).
 assert (A0:(0<=A)%Z) by (apply Z.pow_nonneg;lia).
 assert (B0:(4^35<=B)%Z) by (apply Z.pow_le_mono_r;lia).
 change (4^35)%Z with 1180591620717411303424%Z in B0.
 assert (E:(r*(r+1)*256<=2*B)%Z) by nia.
 replace (r*(r+1)*(256*A))%Z with (A*(r*(r+1)*256))%Z by ring.
 replace (2*(A*B))%Z with (A*(2*B))%Z by ring.
 apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
Definition botGuard P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,None => taggedGap (Pnx P) G
 | None,Some g => fr=FE /\ bigGap P G /\ wordOK P g
 | Some y,None => fr<>FV /\ G=sixGap P /\ feeOK P y
 | Some y,Some g => fr<>FV /\ G=sixGap P /\ feeOK P y /\ wordOK P g
 end.
Definition botMg (v:lin3e257_budget.fields) : Z :=
 let '(_,_,a,b):=v in match a,b with None,None=>1 | Some _,None=>1 | _,_=>2 end.
Definition botFront fr (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in
 match a,b with None,None=>afterGaps fr 1 | Some _,None=>match fr with FE=>FV | _=>FE end | _,_=>F1 end.
Lemma gapAdj_le fr n : gapAdj fr n<=1 /\ gapAdj fr n<=n.
Proof. destruct fr,n;cbn;lia. Qed.
Definition paidOK d r u0 := forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> 0<h -> y<=limit P -> (tollL P<=x)%Z -> endBounds P y (Z.to_N (x-tollL P)).
Definition midOK d r u0 := forall u y K,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> y<=limit P -> (x<tollL P)%Z -> dropAt d x K -> (BQ y<=Z.of_N (6*LpF K))%Z.
Definition leanOK d r u0 := forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 let D:=(tollL P-x)%Z in let g:=(Z.of_N (gapAt d r u h)-4*D-12)%Z in
 u0<=u -> y<=limit P -> (AP P<x<tollL P)%Z ->
 (0<=3*D+12<=64*p4 P)%Z /\ endBounds P y (Z.to_N g).
Definition rowRuns d r u m (v:lin3e257_budget.fields) T := afterPasses d r u (u/2) m (slotRuns (dP d) v T).
Definition midFront fr c t := match t with 0=>afterGaps fr c | S _=>FE end.
Definition rowGrow d r u m := savedCount d r u (u/2) (m-u)+(m-u)*(dP d+3)+u/2+3*dP d+10.
Definition midLow d r u m := match m-u with 0=>savedCount d r u (u/2) 0 | S a=>S a*(dP d+3)+u/2 end.
Definition rowFront d r u m v fr := botFront (midFront fr (savedCount d r u (u/2) (m-u)) (m-u)) v.
