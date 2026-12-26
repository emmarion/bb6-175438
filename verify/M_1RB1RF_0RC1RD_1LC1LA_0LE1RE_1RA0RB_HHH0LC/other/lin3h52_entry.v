From L3 Require lin3e34_tr lin3e41_tow lin3e525_tick lin3e530_ledger lin3e544_head lin3e551_read lin3e552_start lin3e558_quiet lin3e566_core lin3e569_track lin3e570_block lin3e570_lift lin3e570_ready lin3e570_row lin3e570_slots lin3e583_block lin3h41_mass lin3h42_rect lin3h50_bridge.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e34_tr lin3e525_tick.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h41_mass lin3h42_rect lin3e583_block lin3e570_row lin3e570_slots lin3e570_lift lin3e570_block lin3e570_ready lin3e569_track lin3e530_ledger lin3e566_core lin3e551_read lin3e552_start lin3e558_quiet lin3e544_head lin3h50_bridge.
Local Open Scope Z_scope.
Lemma half_odd m : ((2*m+1)/2=m)%nat.
Proof. symmetry. apply (Nat.div_unique _ 2 m 1);lia. Qed.
Lemma half_even m : ((2*m)/2=m)%nat.
Proof. symmetry. apply (Nat.div_unique _ 2 m 0);lia. Qed.
Section Closed.
Variable d : ldat.
Variable r : Z.
Hypothesis L : 2<=dlam d.
Local Notation P := (dP d).
Local Notation f := (rowIn d r).
Local Notation Rl := (rowList d r).
Lemma list_odd h m : h=(2*m+1)%nat -> newL P (f h) (Rl h)=Rl (S h) /\ lastPaid P (f h) (Rl h)=rowPrice d r h.
Proof.
 intro E. split;[|exact (proj1 (price_position d r h L))].
 unfold rowIn,rowList. replace (h/2)%nat with m by (subst h;symmetry;apply half_odd).
 replace (S h/2)%nat with (S m) by (subst h;replace (S (2*m+1)) with (2*S m)%nat by lia;symmetry;apply half_even).
 apply rewrite_ledger;[exact L|lia].
Qed.
Lemma list_even h m : h=(2*m)%nat -> (1<=m)%nat ->
 removelast (newL P (f h) (Rl h))=Rl (S h) /\ lastPaid P (f h) (Rl h)=rowPrice d r h.
Proof.
 intros E M. split;[|exact (proj1 (price_position d r h L))].
 unfold rowIn,rowList. replace (h/2)%nat with m by (subst h;symmetry;apply half_even).
 replace (S h/2)%nat with m by (subst h;replace (S (2*m)) with (2*m+1)%nat by lia;symmetry;apply half_odd).
 apply drop_ledger;[exact L|lia].
Qed.
Theorem row_closed (x:nat->Z) u m G : u=(2*m)%nat ->
 x (S u)=f (S u) -> x (S (S u))=f (S (S u)) -> x (S (S (S u)))=f (S (S (S u))) ->
 x (S (S (S (S u))))=f (S (S (S (S u)))) ->
 qrowR d x u (Rl (S u)) G=(Rl (S (S (S (S u)))),sixGap P,Some (feeAt d r (S u)),Some (savedAt d r (S u) G)) /\
 crsR d x u (Rl (S u)) G=Rl (S (S (S (S (S u))))) /\
 cGR d x u (Rl (S u)) G=keptAt d r (S u) /\
 cvR d x u (Rl (S u)) G=sentAt d r (S u) G.
Proof.
 intros E X1 X2 X3 X4.
 destruct (list_odd (S u) m ltac:(lia)) as [A1 P1].
 destruct (list_even (S (S u)) (S m) ltac:(lia) ltac:(lia)) as [A2 P2].
 destruct (list_odd (S (S (S u))) (S m) ltac:(lia)) as [A3 P3].
 destruct (list_even (S (S (S (S u)))) (S (S m)) ltac:(lia) ltac:(lia)) as [A4 P4].
 assert (Q:qrowR d x u (Rl (S u)) G=(Rl (S (S (S (S u)))),sixGap P,Some (feeAt d r (S u)),Some (savedAt d r (S u) G))).
 { unfold qrowR. cbv zeta. rewrite X1,X2,X3,A1,P1,A2,P2,A3,P3. reflexivity. }
 split;[exact Q|].
 unfold crsR,cGR,cvR. rewrite Q,X4,A4,P4.
 replace (S (S (S (S u)))) with (S u+3)%nat by lia.
 split;[replace (S (S u+3)) with (S (S (S (S (S u))))) by lia;reflexivity|]. split;reflexivity.
Qed.
End Closed.
Section Rect.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis R : rowRect e W x U K.
Local Notation P := (dP e).
Local Notation r := (x 0%nat).
Local Notation Rl := (rowList e r).
Lemma rect_lam : 2<=dlam e.
Proof. destruct R as (_ & _ & _ & Hl & _). lia. Qed.
Theorem rect_closed u m G : u=(2*m)%nat -> (u+4<=U)%nat ->
 qrowR e x u (Rl (S u)) G=(Rl (S (S (S (S u)))),sixGap P,Some (feeAt e r (S u)),Some (savedAt e r (S u) G)) /\
 crsR e x u (Rl (S u)) G=Rl (S (S (S (S (S u))))) /\
 cGR e x u (Rl (S u)) G=keptAt e r (S u) /\
 cvR e x u (Rl (S u)) G=sentAt e r (S u) G.
Proof.
 intros E H. apply (row_closed e r rect_lam x u m G E);apply (rect_input e W x U K R);lia.
Qed.
Theorem stt_closed n : forall u m G, u=(2*m)%nat -> (u+4*n<=U)%nat ->
 sttR e x n u (Rl (S u)) G=
  ((u+4*n)%nat,Rl (S (u+4*n)),match n with O=>G | S n'=>keptAt e r (S (u+4*n')) end).
Proof.
 induction n as [|n IH];intros u m G E H.
 - cbn [sttR]. replace (u+4*0)%nat with u by lia. reflexivity.
 - cbn [sttR]. destruct (rect_closed u m G E ltac:(lia)) as (_ & C1 & C2 & _). rewrite C1,C2.
   rewrite (IH (S (S (S (S u)))) (S (S m)) (keptAt e r (S u)) ltac:(lia) ltac:(lia)).
   replace (S (S (S (S u)))+4*n)%nat with (u+4*S n)%nat by lia.
   destruct n as [|n'].
   + replace (u+4*0)%nat with u by lia. reflexivity.
   + replace (S (S (S (S u)))+4*n')%nat with (u+4*S n')%nat by lia. reflexivity.
Qed.
Theorem xin_closed n u m G : u=(2*m)%nat -> (u+4*n+8<=U)%nat ->
 xinR e x u (Rl (S u)) G n=sentAt e r (S (u+4*n+4)) (keptAt e r (S (u+4*n))).
Proof.
 intros E H. unfold xinR. rewrite (stt_closed n u m G E ltac:(lia)).
 set (G1:=match n with O=>G | S n'=>keptAt e r (S (u+4*n')) end).
 destruct (rect_closed (u+4*n) (m+2*n) G1 ltac:(lia) ltac:(lia)) as (_ & C1 & C2 & _). rewrite C1,C2.
 destruct (rect_closed (S (S (S (S (u+4*n))))) (m+2*n+2) (keptAt e r (S (u+4*n))) ltac:(lia) ltac:(lia)) as (_ & _ & _ & C4).
 rewrite C4. replace (S (S (S (S (u+4*n))))) with (u+4*n+4)%nat by lia. reflexivity.
Qed.
Theorem xin_clock h n G : (16+4*(h+n)<=U)%nat -> (6+2*(h+n)<=K)%nat ->
 xinR e x (4+4*h) (Rl (localDate h)) G n=childClock e r (h+n).
Proof.
 intros HU HK.
 replace (localDate h) with (S (4+4*h)) by (unfold localDate;lia).
 rewrite (xin_closed n (4+4*h) (2+2*h) G ltac:(lia) ltac:(lia)).
 replace (S (4+4*h+4*n)) with (localDate (h+n)) by (unfold localDate;lia).
 replace (S (4+4*h+4*n+4)) with (localDate (S (h+n))) by (unfold localDate;lia).
 rewrite (kept_gap e r (h+n) rect_lam).
 apply route_sent;[exact (proj1 (proj2 R))|].
 intros i Hi. apply (rect_paid e W x U K R);lia.
Qed.
Theorem rect_slots h m G t : h=(2*m+1)%nat -> (h<=U)%nat -> (m<=K)%nat -> B0of P (dM e)<=Z.of_N G ->
 emptySlots e r h G (lvOf P (Rl h,G,None,None)::t) t.
Proof.
 intros E HU HK B.
 assert (Hm:(h/2=m)%nat) by (subst h;apply half_odd).
 assert (Len:length (Rl h)=m) by (rewrite list_length;exact Hm).
 split;[|split;[rewrite visible_row,Len,Hm;reflexivity|reflexivity]].
 split;[split|].
 - exists (Rl h),G,(@None N),(@None N),t. split;[reflexivity|].
   split;[exact (proj1 (budget_solid e (rowIn e r h) (Rl h) (proj1 (rect_fund e W x U K R h HU ltac:(lia)))))|].
   split;[rewrite Len;unfold rowList;rewrite Hm;reflexivity|].
   rewrite Len. cbn [spare]. lia.
 - unfold exactCount. rewrite visible_row,Len. cbn [spare]. lia.
 - unfold stocked,pocket. rewrite visible_row. exact B.
Qed.
End Rect.
