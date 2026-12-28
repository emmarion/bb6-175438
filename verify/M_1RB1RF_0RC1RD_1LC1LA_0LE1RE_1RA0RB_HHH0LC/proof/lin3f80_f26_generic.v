From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e0_to_e0_fastphi e110_to_e766_turn e111_conv_to_int e131_to_f79_base e134_to_i06_rear
 e15_to_e17_bval e17_to_e54_endl e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage
 e33_to_e108_tow e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e556_to_i44_tape e84_to_e734_frozen e9_to_e16_pi.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e93_sweep lin3e707_cost.
Import lin3b2_rle lin3e0_fastphi lin3e9_unit lin3e20_zone lin3e41_tow lin3e108_l1 lin3e111_marg lin3e227_upper lin3e331_unit lin3e525_tick
 lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop lin3e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e718_object lin3e594_prefix
 lin3e716_iter lin3e695_drop lin3e725_tag lin3f17_item lin3f17_row lin3e93_sweep lin3e17_val lin3e51_sweepv lin3e675_zero lin3e707_cost lin3e714_step
 lin3e714_reserve lin3e716_turn lin3f16_older.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque valueAt wideMarker.
Local Notation Sweep := lin3f79_base.StepOKL.
Local Notation paidR := lin3f27_link.paidOK.
Local Notation midR := lin3f27_link.midOK.
Local Notation endR := lin3f27_link.leanOK.
(* Both registers use the same sweep proof. The head bit distinguishes
   rowAt from funding. A tight visit ends at KV. *)
Definition headC (c f:bool) := if c then (if f then 0 else 1) else (if f then 1 else 0).
Definition regC (c:bool) mg P f q b := margin mg (p4 P) (rowK f) (headC c f) q b.
Definition extraC (c f:bool) := if c then 0 else if f then 1 else 0.
Definition endC (c:bool) mg P (tight:bool) y e := if tight then margin mg (p4 P) KV (if c then 1 else 0) (S y) 3 e else regC c mg P false y 3 e.
Definition tightC (d:ldat) (r:Z) u m :=
 let h:=wideMarker d r u in if Z.leb (tollL (dP d)) (valueAt d r u h) then Nat.eqb h m else Nat.eqb (S h) m.
(* A positive marker is paid for by the ordinary row estimate. At marker
   zero the fee can instead be bounded directly at this date. *)
Definition feeReady d r u :=
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 0<h \/ forall y,y<=limit P -> (tollL P<=x)%Z -> endBounds P y (Z.to_N (x-tollL P)).
Definition rowGuards (d:ldat) (r:Z) u m t := forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 feeReady d r v /\ canKeep d r v z /\ pricesFit d r v z /\
 ((h+2<=z \/ (h<z /\ (tollL (dP d)<=valueAt d r v h)%Z)) \/ (a=0 /\ (h<z \/ (h=z /\ (tollL (dP d)<=valueAt d r v h)%Z)))).
Lemma tight_no d r u m : let h:=wideMarker d r u in h+2<=m \/ (h<m /\ (tollL (dP d)<=valueAt d r u h)%Z) -> tightC d r u m=false.
Proof. intros h H. unfold tightC. fold h. destruct (Z.leb_spec (tollL (dP d)) (valueAt d r u h));apply Nat.eqb_neq;lia. Qed.
Lemma guards_le d r u m t : rowGuards d r u m t -> savedCount d r u m t<=m.
Proof.
 intro Can. induction t as [|t IH];[exact (le_n _)|]. pose proof (proj2 (proj2 (proj2 (Can t ltac:(lia))))) as V.
 specialize (IH (fun a X=>Can a ltac:(lia))). cbn [savedCount]. cbv zeta in V. lia.
Qed.
Lemma row_remaining d r u m j : let gs:=skipn j (passGaps d r u m) in
 pricesFit d r u m -> length gs=m-j /\ Forall (taggedGap (dP d)) gs.
Proof.
 intros gs [L G]. split;[unfold gs;now rewrite length_skipn,L|].
 rewrite <-(firstn_skipn j _) in G. apply Forall_app in G. exact (proj2 G).
Qed.
Section Reg.
Variables (c:bool) (mg:Z).
Hypothesis R:(1<=mg)%Z.
Lemma unit_read P f s a gs p g hs y :
 128<=P -> 1<=p -> 64<=y -> y+3+length hs<=limit P -> Forall (taggedGap P) hs -> endBounds P y g ->
 vtrain s (gs++dtsN p)=Some a -> regC c mg P f y 2 a ->
 exists obj len e,Sweep s obj len e /\ endC c mg P (negb f && Nat.eqb (length hs) 0) (y+2+length hs+extraC c f) e /\
  forall B,den (trailRuns gs (runsA p (Some g) (trailRuns hs B))) 0inf=obj (den B 0inf).
Proof.
 intros L J Q U T ([A B] & Rs) Tr Va.
 pose proof (small_cost P y L ltac:(unfold limit in U;lia)) as Sc. pose proof (big_price P L) as Bp. set (h1:=if c then 1 else 0).
 assert (W:exists v e,vobj s (OA (gs++dtsN p) g)=Some v /\ vtrain v hs=Some e /\ endC c mg P (negb f && Nat.eqb (length hs) 0) (y+2+length hs+extraC c f) e).
 { cbn [vobj]. rewrite Tr. destruct f;cbn [negb andb endC].
   - destruct (bank_end mg (p4 P) K1 (headC c true) y a g KE h1 (if c then 2+y else 3+y) R Sc Bp Q ltac:(discriminate) Va A B ltac:(unfold h1;destruct c;reflexivity)) as (v & O & V).
     rewrite Rs in V. destruct (tagged_train mg P KE h1 hs R L ltac:(discriminate) T (if c then 2+y else 3+y) v ltac:(destruct c;lia) ltac:(destruct c;lia) V) as (e & X & W).
     exists v,e. split;[exact O|]. split;[exact X|]. replace (y+2+length hs+extraC c true) with ((if c then 2+y else 3+y)+length hs) by (destruct c;cbn [extraC];lia). exact W.
   - destruct (bank_end mg (p4 P) KE h1 y a g KV h1 (3+y) R Sc Bp Q ltac:(discriminate) Va A B ltac:(unfold h1;destruct c;reflexivity)) as (v & O & V).
     rewrite Rs in V. replace (extraC c false) with 0 by (destruct c;reflexivity). destruct T as [|g0 hs G0 T];cbn [length Nat.eqb] in *.
     + exists v,v. split;[exact O|]. split;[reflexivity|]. cbn [endC]. replace (S (y+2+0+0)) with (3+y) by lia. exact V.
     + destruct (rejoin_h mg P h1 (3+y) v g0 R L ltac:(lia) V G0) as (w & X0 & V0).
       destruct (tagged_train mg P KE h1 hs R L ltac:(discriminate) T (3+y) w ltac:(lia) ltac:(lia) V0) as (e & X & W).
       exists v,e. split;[exact O|]. split;[cbn [vtrain];rewrite X0;exact X|]. replace (y+2+S (length hs)+0) with (3+y+length hs) by lia. exact W. }
 destruct W as (v & e & O & X & E). do 2 eexists. exists e. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X))|]. split;[exact E|].
 intro B0. rewrite (view_unit gs p g (trailRuns hs B0) J),trailRuns_den,markers. reflexivity.
Qed.
Variables (d:ldat) (r:Z).
(* one visit, paid or lean, at any marker and from any residue of the register *)
Theorem visit_read f b u m q s :
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in let D:=(tollL P-x)%Z in
 128<=P -> fitsRow d r u m -> pricesFit d r u m -> 64<=q -> q+P+4+(m-h)<=limit P ->
 ((tollL P<=x)%Z -> endBounds P (q+P+1) (Z.to_N (x-tollL P))) ->
 ((x<tollL P)%Z -> linedUp d /\ (AP P<x)%Z /\ digitOK d r u /\
  (forall y K,y<=limit P -> (x<tollL P)%Z -> dropAt d x K -> (BQ y<=Z.of_N (6*LpF K))%Z) /\
  (forall y,y<=limit P -> (AP P<x<tollL P)%Z -> (0<=3*D+12<=64*p4 P)%Z /\ endBounds P y (Z.to_N (Z.of_N (gapAt d r u h)-4*D-12)))) ->
 regC c mg P f q b s ->
 exists obj len e,Sweep s obj len e /\ endC c mg P (negb f && tightC d r u m) (q+P+3+(m-h)+extraC c f) e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P x D L Fit G Q V Fee Ld A. unfold tightC,putRear. unfold fitsRow in Fit. cbv zeta in Fit. fold h P x in Fit|-*.
 pose proof (rowK_ok f) as Jv. destruct (Z.leb (tollL P) x) eqn:Cost.
 - apply Z.leb_le in Cost. assert (J:h<=m) by (destruct Fit as [J|[J _]];lia). destruct (row_remaining d r u m h G) as [Len T].
   destruct (lin3f17_item.paid_train mg _ _ R Jv P q s L Q ltac:(lia) A) as (a & Tr & Va).
   destruct (unit_read P f s a [sixGap P] P _ _ (q+P+1) L ltac:(lia) ltac:(lia) ltac:(rewrite Len;lia) T (Fee Cost) Tr Va) as (o & l & e & Run & M & I).
   exists o,l,e. split;[exact Run|]. split;[|exact I]. rewrite Len in M.
   replace (Nat.eqb h m) with (Nat.eqb (m-h) 0) by (destruct (Nat.eqb_spec h m),(Nat.eqb_spec (m-h) 0);lia).
   replace (q+P+3+(m-h)) with (q+P+1+2+(m-h)) by lia. exact M.
 - apply Z.leb_gt in Cost. destruct (Ld Cost) as (Ln & F & X & Mid & End). assert (J:h<m) by (destruct Fit as [J|[_ J]];[exact J|unfold lin3e664_head.pays in J;cbv zeta in J;fold h P x in J;lia]).
   destruct (row_remaining d r u m (S h) G) as [Len T]. pose proof (proj2 (aligned_drop d _ Ln X (conj F Cost))) as Dr. fold (fall d x) in Dr. set (p:=fall d x) in *.
   pose proof (proj1 Dr) as Fp. change (dP d) with P in Fp. destruct (End (q+P+2) ltac:(lia) (conj F Cost)) as [Z0 Out]. set (t:=Z.to_N (3*D+14)).
   assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z) by (unfold t,D in *;lia).
   destruct (lin3f17_item.lean_train mg _ _ R Jv P p q s t L Fp Q ltac:(lia) A (proj1 Z1) (proj2 Z1) (Mid (S (S q+(P-p-1))) p ltac:(lia) Cost Dr)) as (a & Tr & Va).
   destruct (unit_read P f s a (sixGap P::leanGs p (P-p-1) t) p _ _ (q+P+2) L (proj1 Fp) ltac:(lia) ltac:(rewrite Len;lia) T Out Tr Va) as (o & l & e & Run & M & I).
   exists o,l,e. split;[exact Run|]. split;[|exact I]. rewrite Len in M.
   replace (Nat.eqb (S h) m) with (Nat.eqb (m-S h) 0) by (destruct (Nat.eqb_spec (S h) m),(Nat.eqb_spec (m-S h) 0);lia).
   replace (q+P+3+(m-h)) with (q+P+2+2+(m-S h)) by lia. exact M.
Qed.
Variable u0:nat.
Hypothesis Hreg:128<=dP d.
Hypothesis Hlined:linedUp d.
Hypothesis Hpaid:paidR d r u0.
Hypothesis Hmid:midR d r u0.
Hypothesis Hend:endR d r u0.
Theorem row_read f b u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 u0<=u -> feeReady d r u -> canKeep d r u m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P -> regC c mg P f q b s ->
 exists obj len e,Sweep s obj len e /\ endC c mg P (negb f && tightC d r u m) (q+P+3+(m-h)+extraC c f) e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P U Fee (_ & Fit & F & X & _) G Q V A.
 refine (visit_read f b u m q s Hreg Fit G Q V _
   (fun _=>conj Hlined (conj F (conj X (conj (fun y K=>Hmid u y K U) (fun y=>Hend u y U))))) A).
 destruct Fee as [H|H];[apply (Hpaid u _ U H)|apply H];fold P;lia.
Qed.
Theorem row_rewind u m t : let P:=dP d in
 u0<=u -> rowGuards d r u m t -> forall f w b s,64<=w -> w+t*(P+3)+m+1+extraC c f<=limit P+savedCount d r u m t -> regC c mg P f w b s ->
 exists obj len e y,Sweep s obj len e /\
  match t with 0=>regC c mg P f y b e | S a=>endC c mg P ((match a with 0=>negb f | S _=>true end) && tightC d r u m) y e end /\
  y+savedCount d r u m t=w+t*(P+3)+m+(match t with 0=>0 | S _=>extraC c f end) /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros P U. induction t as [|t IH];intros Can f w b s Q L A.
 - do 2 eexists. exists s,w. split;[exact (lin3f79_base.StepOKL_id s)|]. split;[exact A|]. split;[cbn [Nat.mul savedCount];lia|]. intro B. reflexivity.
 - destruct (Can t (Nat.lt_succ_diag_r _)) as (H & Step & G & Alt). pose proof (guards_le d r u m t (fun a X=>Can a ltac:(lia))) as Z.
   cbn [savedCount] in L|-*. rewrite Nat.mul_succ_l in L|-*. set (z:=savedCount d r u m t) in *. set (h:=wideMarker d r (u+t)) in *.
   destruct (row_read f b (u+t) z w s ltac:(lia) H Step G Q ltac:(fold h P;lia) A) as (o1 & l1 & e1 & Run1 & M1 & D1). fold h P in M1. destruct t as [|t'].
   + cbn [savedCount Nat.mul rearAfter] in *. unfold z,h in *. rewrite Nat.add_0_r in *. exists o1,l1,e1,(w+P+3+(m-wideMarker d r u)+extraC c f).
     split;[exact Run1|]. split;[exact M1|]. split;[lia|exact D1].
   + assert (Tg:tightC d r (u+S t') z=false) by (apply tight_no;destruct Alt as [Alt|[J _]];[exact Alt|discriminate J]).
     rewrite Tg,Bool.andb_false_r in M1. cbn [endC] in M1.
     destruct (IH (fun a X=>Can a ltac:(lia)) false (w+P+3+(z-h)+extraC c f) 3 e1 ltac:(lia) ltac:(replace (extraC c false) with 0 by (destruct c;reflexivity);lia) M1)
       as (o2 & l2 & e2 & y & Run2 & M2 & Y & D2). replace (extraC c false) with 0 in Y by (destruct c;reflexivity).
     exists (fun x=>o1 (o2 x)),(l1+l2),e2,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[destruct t';exact M2|]. split;[lia|].
     intro B. change (rearAfter d r u m (S (S t')) B) with (putRear d r (u+S t') z (rearAfter d r u m (S t') B)). rewrite D1,D2. reflexivity.
Qed.
End Reg.
