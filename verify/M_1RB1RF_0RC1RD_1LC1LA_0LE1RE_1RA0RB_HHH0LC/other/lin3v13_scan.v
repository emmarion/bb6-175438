From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1 lin3e17_val lin3e20_zone lin3e227_upper lin3e41_tow lin3e51_sweepv lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e675_drop lin3e695_drop lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e718_object lin3e725_tag lin3e727_middle lin3e727_six lin3e93_sweep lin3e9_unit lin3h97_row lin3h97_scan lin3i03_meter lin3i03_scan.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_unit lin3e17_val lin3e20_zone lin3e41_tow lin3e51_sweepv lin3e108_l1 lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e675_drop lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e716_rear lin3e717_paid lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e725_tag lin3e727_six lin3e727_middle lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep lin3h97_scan lin3i03_meter lin3i03_scan.
Local Open Scope nat_scope.
Definition endF mg P (tight:bool) y e :=
 if tight then margin mg (p4 P) KV 1 (S y) 3 e else funding mg false P y 3 e.
Definition tightAt (d:ldat) (r:Z) u m :=
 let h:=wideMarker d r u in
 if Z.leb (tollL (dP d)) (valueAt d r u h) then Nat.eqb h m else Nat.eqb (S h) m.
Definition guardsV (d:ldat) (r:Z) u m t :=
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ canKeep d r v z /\ pricesFit d r v z /\
 ((h+2<=z \/ (h<z /\ (tollL (dP d)<=valueAt d r v h)%Z)) \/
  (a=0 /\ (h<z \/ (h=z /\ (tollL (dP d)<=valueAt d r v h)%Z)))).
Lemma guards_V d r u m t : guardsW d r u m t -> guardsV d r u m t.
Proof. intros G a A. destruct (G a A) as (H & J & K & F). exact (conj H (conj J (conj K (or_introl F)))). Qed.
Lemma savedV_le d r u m t : guardsV d r u m t -> savedCount d r u m t<=m.
Proof.
 intro Can. induction t as [|t IH0];[exact (le_n _)|].
 pose proof (proj2 (proj2 (proj2 (Can t ltac:(lia))))) as V.
 specialize (IH0 (fun a X=>Can a ltac:(lia))). cbn [savedCount]. cbv zeta in V. lia.
Qed.
Lemma unit_last mg f P q s gs p g y :
 (1<=mg)%Z -> 128<=P -> 1<=p -> 64<=y -> y+3<=limit P -> endBounds P y g ->
 (exists a,vtrain s (gs++dtsN p)=Some a /\ funding mg f P y 2 a) ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ endF mg P (negb f) (y+2) e /\
  forall B,den (trailRuns gs (runsA p (Some g) B)) 0inf=obj (den B 0inf).
Proof.
 intros R L J Q U ([A B] & T) (a & E & F) _.
 assert (S0:=small_cost P y L ltac:(unfold limit in U;lia)).
 assert (Fin:exists u,vend a true g=Some u /\ endF mg P (negb f) (y+2) u).
 { destruct f;cbn [negb endF].
   - destruct (bank_end mg (p4 P) K1 0 y a g KE 1 (2+y) R S0 (big_price _ L) Q
       ltac:(discriminate) F A B eq_refl) as (u & V & M).
     rewrite T in M. exists u. split;[exact V|]. replace (y+2) with (2+y) by lia. exact M.
   - destruct (bank_end mg (p4 P) KE 1 y a g KV 1 (3+y) R S0 (big_price _ L) Q
       ltac:(discriminate) F A B eq_refl) as (u & V & M).
     rewrite T in M. exists u. split;[exact V|]. replace (S (y+2)) with (3+y) by lia. exact M. }
 destruct Fin as (u & V & M).
 assert (O:vobj s (OA (gs++dtsN p) g)=Some u) by (cbn [vobj];rewrite E;exact V).
 do 2 eexists. exists u. split;[exact (fullM_motion _ _ _ _ O)|]. split;[exact M|].
 intro B0. rewrite (view_unit gs p g B0 J). reflexivity.
Qed.
Section RowV.
Variables (d:ldat) (r:Z) (u0:nat).
Hypothesis Hrow:lin3h97_row.rowOK d r u0.
Lemma paid_last mg f u q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h -> pricesFit d r u h ->
 64<=q -> q+P+4<=limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ endF mg P (negb f) (q+P+3) e /\
  forall B,den (paidRear d r u h (remainderAt d r u h h B)) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H G Q V Pay A.
 destruct Hrow as (L & _ & Hpaid & _ & _). fold P in L.
 pose proof (Hpaid u (q+P+1) U H ltac:(fold P;lia) Pay) as E.
 destruct (unit_last mg f P q s [sixGap P] P _ (q+P+1) R L ltac:(lia) ltac:(lia) ltac:(lia) E
   (whole_train mg f P q s R L Q ltac:(lia) A) A) as (obj & len & e & Run & M & D).
 exists obj,len,e. split;[exact Run|]. split.
 - replace (q+P+3) with (q+P+1+2) by lia. exact M.
 - intro B. unfold remainderAt. rewrite (skipn_all2 (passGaps d r u h)) by (rewrite (proj1 G);lia).
   exact (D B).
Qed.
Lemma lean_last mg f u q s p :
 let h:=wideMarker d r u in let P:=dP d in
 let x:=valueAt d r u h in
 (1<=mg)%Z -> u0<=u ->
 64<=q -> q+P+5<=limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ endF mg P (negb f) (q+P+4) e /\
  forall B,den (leanRear d r u h p B) 0inf=obj (den B 0inf).
Proof.
 intros h P x R U Q V E D A.
 destruct Hrow as (L & _ & _ & Hmid & Hend). fold P in L.
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (Hmid u (S (S q+j)) p U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (Hend u (q+P+2) U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold h P x in Z0. lia. }
 destruct (unit_last mg f P q s (sixGap P::leanGs p j t) p _ (q+P+2) R L ltac:(lia) ltac:(lia) ltac:(lia) Out
   (short_train mg f P p q s t R L F Q ltac:(lia) A Z1 G) A) as (obj & len & e & Run & M & I).
 exists obj,len,e. split;[exact Run|]. split.
 - replace (q+P+4) with (q+P+2+2) by lia. exact M.
 - intro B. exact (I B).
Qed.
Theorem turn_v mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h ->
 canKeep d r u m -> pricesFit d r u m ->
 (h<m \/ (h=m /\ (tollL P<=valueAt d r u h)%Z)) ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ endF mg P (negb f && tightAt d r u m) (q+P+3+(m-h)) e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H Keep G Alt Q V A.
 destruct (tightAt d r u m) eqn:Tg.
 - rewrite Bool.andb_true_r. unfold tightAt in Tg. fold h in Tg.
   destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
   + pose proof Cost as Cost2. apply Z.leb_le in Cost2. apply Nat.eqb_eq in Tg.
     assert (G':pricesFit d r u h) by (rewrite Tg;exact G).
     destruct (paid_last mg f u q s R U H G' Q ltac:(fold P;lia) Cost2 A) as (obj & len & e & Run & M & I).
     exists obj,len,e. split;[exact Run|]. split.
     * replace (q+P+3+(m-h)) with (q+P+3) by lia. exact M.
     * intro B. unfold putRear. fold h. rewrite Cost. rewrite <-Tg. exact (I B).
   + pose proof Cost as Cost2. apply Z.leb_gt in Cost2. apply Nat.eqb_eq in Tg.
     destruct Keep as (_ & _ & F & X & _).
     pose proof (proj2 (aligned_drop d _ (proj1 (proj2 Hrow)) X (conj F Cost2))) as D.
     destruct (lean_last mg f u q s (fall d (valueAt d r u h)) R U Q ltac:(fold h P;lia) (conj F Cost2) D A)
       as (obj & len & e & Run & M & I).
     exists obj,len,e. split;[exact Run|]. split.
     * replace (q+P+3+(m-h)) with (q+P+4) by lia. exact M.
     * intro B. unfold putRear. fold h. rewrite Cost. unfold remainderAt.
       rewrite (skipn_all2 (passGaps d r u m)) by (rewrite (proj1 G);lia). exact (I B).
 - rewrite Bool.andb_false_r.
   assert (Alt2:h+2<=m \/ (h<m /\ (tollL P<=valueAt d r u h)%Z)).
   { unfold tightAt in Tg. fold h in Tg.
     destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
     - apply Z.leb_le in Cost. apply Nat.eqb_neq in Tg. right. split;[lia|exact Cost].
     - apply Z.leb_gt in Cost. apply Nat.eqb_neq in Tg. left. fold P in Cost. lia. }
   exact (lin3i03_scan.turn_c d r u0 Hrow mg f u m q s R U H Keep G Alt2 Q V A).
Qed.
Theorem rewind_v mg u m t :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> guardsV d r u m t ->
 forall (f:bool) w s,64<=w -> w+t*(P+3)+m+1<=limit P+savedCount d r u m t ->
 funding mg f P w 3 s ->
 exists obj len e y,StepM s obj len e /\
  match t with
  | 0=>funding mg f P y 3 e
  | S a=>endF mg P ((match a with 0=>negb f | S _=>true end) && tightAt d r u m) y e
  end /\
  y+savedCount d r u m t=w+t*(P+3)+m /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros P R U. induction t as [|t IH];intros Can f w s Q L A.
 - pose proof (trainM_ok [] s s eq_refl) as Run0.
   do 2 eexists. exists s,w. split;[exact Run0|]. split;[exact A|].
   split;[cbn [Nat.mul savedCount];lia|]. intro B. reflexivity.
 - destruct t as [|t'].
   + destruct (Can 0 ltac:(lia)) as (H & Step & G & Alt). cbn [savedCount] in H,Step,G,Alt,L|-*.
     rewrite Nat.add_0_r in H,Step,G,Alt,L|-*.
     set (h:=wideMarker d r u) in *.
     assert (Alt2:h<m \/ (h=m /\ (tollL P<=valueAt d r u h)%Z)).
     { destruct Alt as [[J|[J K]]|[_ [J|J]]];[left;lia|left;exact J|left;exact J|right;exact J]. }
     destruct (turn_v mg f u m w s R U H Step G Alt2 Q ltac:(fold h P;lia) A) as (o1 & l1 & e1 & Run1 & M1 & D1).
     fold h P in M1.
     exists o1,l1,e1,(w+P+3+(m-h)). split;[exact Run1|]. split;[exact M1|].
     split;[lia|]. intro B. cbn [rearAfter savedCount]. rewrite Nat.add_0_r. exact (D1 B).
   + destruct (Can (S t') (Nat.lt_succ_diag_r _)) as (H & Step & G & Alt).
     pose proof (savedV_le d r u m (S t') (fun a X=>Can a ltac:(lia))) as Z.
     set (z:=savedCount d r u m (S t')) in *. set (h:=wideMarker d r (u+S t')) in *.
     assert (Alt2:h+2<=z \/ (h<z /\ (tollL (dP d)<=valueAt d r (u+S t') h)%Z)).
     { destruct Alt as [J|[J _]];[exact J|discriminate J]. }
     assert (L2:w+S t'*(P+3)+P+3+m+1<=limit P+h).
     { change (savedCount d r u m (S (S t'))) with h in L. rewrite Nat.mul_succ_l in L. lia. }
     assert (Hz:h<=z) by (destruct Alt2;lia).
     destruct (lin3i03_scan.turn_c d r u0 Hrow mg f (u+S t') z w s R ltac:(lia) H Step G Alt2 Q ltac:(fold h P;lia) A)
       as (o1 & l1 & e1 & Run1 & M1 & D1).
     fold h P in M1.
     destruct (IH (fun a X=>Can a ltac:(lia)) false (w+P+3+(z-h)) e1 ltac:(lia) ltac:(fold z;lia) M1)
       as (o2 & l2 & e2 & y & Run2 & M2 & Y & D2).
     exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,y.
     split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
     split;[destruct t';exact M2|].
     split;[change (savedCount d r u m (S (S t'))) with h;fold z in Y;rewrite Nat.mul_succ_l;lia|].
     intro B. change (rearAfter d r u m (S (S t')) B) with (putRear d r (u+S t') z (rearAfter d r u m (S t') B)).
     rewrite D1,D2. reflexivity.
Qed.
End RowV.
