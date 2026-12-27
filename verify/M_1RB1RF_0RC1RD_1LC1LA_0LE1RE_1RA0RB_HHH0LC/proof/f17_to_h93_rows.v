(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e17_to_f74_low
 e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e259_to_i38_budget e26_to_e485_digits e318_to_e675_turn
 e331_pack_to_pack e343_to_e695_law e445_to_i49_final e448_to_f23_slots e491_to_e706_join e51_to_e93_frz e650_to_xv4_visit e674_to_i47_put
 e678_to_e716_rear e714_to_x04_gap e84_to_e714_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f17_item.
Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e108_l1 lin3e111_int lin3e111_marg lin3e123_tg lin3e331_unit lin3e525_tick
 lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Section Row.
Variables (mg:Z) (kk:kd) (hh:nat).
Hypothesis R1:(1<=mg)%Z.
Hypothesis Jv:kk<>KV.
Definition creditG P q b := margin mg (p4 P) kk hh q b.
Lemma high_first P q s :
 128<=P -> 64<=q<=limit P -> creditG P q 3 s ->
 exists a,vmk s (sixGap P)=Some a /\ creditG P (S q) 2 a.
Proof.
 intros L Q F.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price P L). lia. }
 destruct (scale_marker mg P kk hh q 3 s _ ltac:(lia) L Q Jv F G)
   as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. exists a. exact (conj E V).
Qed.
Lemma high_series P p js :
 128<=P -> Forall (fun i=>p+i<=P) js ->
 forall q s,64<=q -> q+length js<=limit P -> creditG P q 2 s ->
 exists d,vtrain s (List.map (fun i=>(6*LpF (p+i))%N) js)=Some d /\
 creditG P (q+length js) 2 d.
Proof.
 intros L A. induction A as [|i js I F IH];intros q s Q C H;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s. auto.
 - destruct (six_bound _ _ I) as (Y & U).
   destruct (bank_marker mg (p4 P) kk hh q 2 s (6*LpF (p+i))%N ltac:(clear - R1;lia)
     (small_cost P q L ltac:(unfold limit in C;(clear - C;lia))) (big_price _ L) Q Jv H
     ltac:(unfold mkGc;destruct kk;try lia;congruence) U) as (a & E & B).
   rewrite six_res in B. cbn [List.map vtrain]. rewrite E.
   replace (q+S (length js)) with (S q+length js) by lia.
   exact (IH (S q) _ ltac:(lia) ltac:(lia) B).
Qed.
Lemma paid_train P q s :
 128<=P -> 64<=q -> q+P+1<=limit P -> creditG P q 3 s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ creditG P (q+P+1) 2 d.
Proof.
 intros L Q U H. destruct (high_first P q s L ltac:(lia) H) as (a & E & D).
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 exact (scale_six mg P kk hh P ltac:(lia) L Jv
    (le_n _) (S q) a ltac:(lia) ltac:(lia) D).
Qed.
Lemma splice_read P p q s g :
 128<=P -> p<=P -> 64<=q -> q+2<=limit P -> creditG P q 2 s ->
 (4<=Z.of_N g)%Z -> (Z.of_N g<=64*p4 P)%Z -> (BQ (S q)<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s [g;sixGap p]=Some d /\ creditG P (q+2) 2 d.
Proof.
 intros L J Q U F G4 B G.
 destruct (bank_marker mg (p4 P) kk hh q 2 s g ltac:(lia)
    (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q Jv
    F ltac:(unfold mkGc;destruct kk;try lia;congruence) B) as (a & E & V).
 assert (C:(mkGc kk (rN g) (S q)<=Z.of_N (sixGap p))%Z).
 { pose proof (proj1 (six_bound p P J)) as Y6. unfold sixGap in *. unfold mkGc. destruct kk,(rN g) as [|[|[|[|[|b]]]]];try (clear - G Y6;lia);congruence. }
 destruct (bank_marker mg (p4 P) kk hh (S q) _ a _ ltac:(lia)
    (small_cost P (S q) L ltac:(unfold limit in U;lia)) (big_price _ L) ltac:(lia)
    Jv V C (proj2 (six_bound p P J))) as (d & W & H).
 unfold sixGap in H. rewrite six_res in H. exists d. cbn [vtrain]. rewrite E,W.
 replace (q+2) with (S (S q)) by lia. auto.
Qed.
Theorem lean_train P p q s t :
 let j:=P-p-1 in
 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> creditG P q 3 s ->
 (4<=Z.of_N (t-2)%N)%Z -> (Z.of_N (t-2)%N<=64*p4 P)%Z -> (BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ creditG P (q+P+2) 2 d.
Proof.
 intros j L J Q U F G4 B G.
 destruct (high_first P q s L ltac:(lia) F) as (a & E & D).
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (high_series P p _ L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D)
   as (b & X & Y). rewrite A in Y.
 destruct (splice_read P p (S q+j) b (t-2)%N L ltac:(clear - J;lia) ltac:(clear - G4 J Q j;lia)
   ltac:(unfold j in *;(clear - G4 J L U;lia)) Y G4 B G) as (c & Z0 & R).
 destruct (scale_six mg P kk hh p ltac:(lia) L Jv ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;lia) R) as (d & M & N0).
 exists d. split.
 - rewrite lean_fast. unfold fast_lean. cbn [app vtrain]. rewrite E,<-app_assoc,vtrain_app,X.
   rewrite vtrain_app. unfold sixGap in Z0. rewrite Z0. exact M.
 - replace (q+P+2) with (S q+j+2+p) by (unfold j;lia). exact N0.
Qed.
End Row.
End lin3f17_item.

Module lin3f27_link.
Import lin3e0_fastphi lin3e9_unit lin3e17_val lin3e20_zone lin3e41_tow lin3e51_sweepv lin3e111_marg lin3e227_upper lin3e525_tick lin3e573_order
 lin3e657_gap lin3e659_bound lin3e675_drop lin3e707_cost lin3e714_reserve lin3e716_iter lin3e717_paid lin3e715_saved lin3e51_wakef lin3f10_guard
 lin3e714_step lin3e714_train lin3f16_older lin3e257_budget lin3e105_skel lin3e766_roll lin3e729_slots lin3f17_item lin3f17_row lin3e93_sweep.
Local Opaque lin3e27_geo.lam2 lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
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
Lemma lift_cost r a n : rOK r -> a+35+Z.to_nat (r-536870912)<=n -> lin3xs6_rel.liftR r (p4 a) n.
Proof. intros (R & _) H. apply lin3xs6_rel.liftR_ok;[exact R|lia]. Qed.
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
End lin3f27_link.

Module lin3h93_rows.
Import lin3e20_zone lin3e41_tow lin3e323_base lin3e570_row lin3e594_prefix lin3e716_rear lin3e716_iter.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Lemma remainder_at d r u h G a b z R n :
 lin3e662_split.remainderRuns d r u h G a b z R=
 remainderAt d r u (u/2) h (lin3e729_slots.slotRuns (dP d) (n,G,a,b) (runsZ (Pnx (dP d)) z R)).
Proof.
 unfold lin3e662_split.remainderRuns,remainderAt,lin3e729_slots.slotRuns,passGaps,saved,lin3e570_row.rowList.
 cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
Theorem full_rows d r u t v X :
 trailRuns (passGaps d r (u+t) (savedCount d r u (u/2) t)) (rearAfter d r u (u/2) t (lin3e729_slots.slotRuns (dP d) v X))=
 lin3f27_link.rowRuns d r u (u+t) v X.
Proof.
 unfold lin3f27_link.rowRuns,lin3e766_roll.afterPasses. replace (u+t-u) with t by lia. reflexivity.
Qed.
Theorem full_rowsE d r u h t m sc v X :
 h=u/2 -> m=u+t -> sc=savedCount d r u h t ->
 trailRuns (passGaps d r m sc) (rearAfter d r u h t (lin3e729_slots.slotRuns (dP d) v X))=
 lin3f27_link.rowRuns d r u m v X.
Proof. intros -> -> ->. exact (full_rows d r u t v X). Qed.
End lin3h93_rows.
