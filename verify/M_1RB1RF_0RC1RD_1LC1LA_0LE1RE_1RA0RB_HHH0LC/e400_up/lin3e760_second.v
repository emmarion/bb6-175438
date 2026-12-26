From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e17_val lin3e20_zone lin3e38_lvl lin3e41_tow lin3e51_sweepv lin3e107_cfold lin3e107_sweep lin3e108_l1 lin3e223_place lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e608_fold lin3e659_bound lin3e671_law lin3e675_drop lin3e714_train lin3e714_unit lin3e715_saved lin3e716_rear lin3e717_paid lin3e93_sweep lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e548_cut lin3e702_case lin3e668_law lin3e720_law lin3e96_ind lin3e722_room lin3e722_place lin3e719_room lin3e719_back lin3e720_second lin3e221_loop lin3e722_read lin3e39_sz lin3e77_real lin3e17_ret lin3e723_train lin3e723_intro lin3e722_law lin3e437_six lin3e554_source lin3e653_start lin3e724_law lin3e725_tag lin3e725_space lin3e725_prefix lin3e727_six lin3e695_line lin3e726_paid lin3e726_lean lin3e727_middle lin3e727_object lin3e727_paid lin3e725_law lin3e727_rewind lin3e727_after lin3e758_meter lin3e760_motion.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 valueAt wideMarker.
Definition metRead cap n P q R c := tracked cap n 9 false P q R c.
Definition metFrozen cap n P q R dst :=
 exists d W G t,ahead P q d /\ Rep d W G /\ dst=counted n d W G t (den R) /\ meter cap d W G t.
Definition metPast cap n P q b R dst :=
 exists d W G t,pastB P q b d /\ Rep d W G /\ dst=counted n d W G t (den R) /\ meter cap d W G t.
Theorem carry_read_fee cap n P q g R c :
 slotSpace P q -> priceA P g ->
 metRead cap n P q (trailRuns [sixGap P] (runsA P (Some g) R)) c ->
 exists dst,c -[tm]->* dst /\ metFrozen cap n P (q+P+4) R dst.
Proof.
 intros Room G (s & W & X & t & H & A & -> & Meter).
 destruct (pass_fee _ _ _ _ Room G H) as (d & O & F).
 destruct (full_motion _ _ _ _ O _ _ A (Lpin n) t (den R 0inf)) as (W1 & G1 & t1 & B & Path & Count).
 unfold counted. rewrite view_unit by (pose proof (proj1 Room);lia).
 eexists. split;[exact Path|]. exists d,W1,G1,t1. refine (conj F (conj B (conj eq_refl _))).
 exact (meter_full cap _ _ _ _ _ _ _ _ _ _ Meter A O Count).
Qed.
Theorem carry_advance_slots cap n q C c B :
 let k:=level n in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 lowerBand k q -> wideRoom k q ->
 metRead cap (S n) (upperP k) (afterRootSize n q) (bothRear k C B) c ->
 exists dst,c -[tm]->* dst /\ metFrozen cap (S n) (upperP k) (slotSize n q) (frozenRear k C B) dst.
Proof.
 intros k K F L H A J Read.
 exact (carry_read_fee cap (S n) _ _ _ (frozenRear k C B) c
   (slot_space n q K A J) (placement k C K F L H) Read).
Qed.
Theorem carry_read_frozen cap n P q g R c :
 ChSz P -> wideEnough P q -> priceB P g ->
 metFrozen cap n P q (runsB P (Some g) R) c ->
 exists dst,c -[tm]->* dst /\ metPast cap n P (q+PEof P) (residueB P g) R dst.
Proof.
 intros Word W Band (s & Y & G & t & A & D & -> & Meter).
 destruct (pass_B _ _ _ _ Word W Band A) as (a & E & K).
 assert (V:vsweepX s [OB (2*P+3) g]=Some a).
 { cbn [vsweepX]. rewrite E. reflexivity. }
 destruct (sweep_lawC _ _ _ V _ _ D (Lpin n) t (den R 0inf)) as (Y1 & G1 & t1 & B & Path & Count).
 unfold counted,runsB. rewrite sRuns_den. cbn [den].
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 replace (S (2*P+3)) with (PEof P) by (unfold PEof;lia).
 eexists. split;[exact Path|]. exists a,Y1,G1,t1. refine (conj K (conj B (conj eq_refl _))).
 exact (meter_old cap _ _ _ _ _ _ _ _ _ Meter D V Count).
Qed.
Definition carry_atSecond cap n q C B dst :=
 let k:=level n in metPast cap (S n) (upperP k) (twoSize n q) 3 (secondTail k C B) dst.
Theorem carry_second_arrival cap n q C B c :
 let k:=level n in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 ->
 lowerBand k q -> wideRoom k q ->
 metFrozen cap (S n) (upperP k) (slotSize n q) (frozenRear k C B) c ->
 exists dst,c -[tm]->* dst /\ carry_atSecond cap n q C B dst.
Proof.
 intros k K F L H T W G.
 destruct (merge_price k C K F L H) as [Price Digit].
 destruct (slot_space n q K T W) as (J & U & _ & S0).
 fold k in U,S0.
 assert (A:wideEnough (upperP k) (slotSize n q)).
 { apply wider;[unfold slotSize;fold k;lia|exact J|unfold slotSize;fold k;lia]. }
 destruct (carry_read_frozen cap (S n) (upperP k) (slotSize n q) (merged k (S (finalCall C))) (secondTail k C B) c (chPL k 1 ltac:(lia)) A Price G)
    as (dst & Run & End).
 rewrite Digit in End. exists dst. exact (conj Run End).
Qed.
Theorem carry_pass_second_prefix cap n P q gs R c :
 128<=Pnx P -> 64<=q -> q+length gs<=lin3e714_train.limit (Pnx P) ->
 Forall (taggedGap (Pnx P)) gs ->
 metPast cap n P q 3 (trailRuns gs R) c ->
 exists dst,c -[tm]->* dst /\ metPast cap n P (q+length gs) 3 R dst.
Proof.
 intros L Q C X (s & W & G & t & H & A & -> & Meter).
 destruct (same_train 10 _ K1 0 gs ltac:(lia) L ltac:(discriminate) X q s Q C H)
   as (d & E & V).
 destruct (vtrainC_ok _ _ _ E _ _ A (Lpin n) t (den R 0inf)) as (W1 & G1 & t1 & F & Run & Count).
 rewrite <-lin3e331_unit.markers in Run. unfold counted. rewrite trailRuns_den.
 eexists. split;[exact Run|]. exists d,W1,G1,t1. refine (conj V (conj F (conj eq_refl _))).
 exact (meter_train cap _ _ _ _ _ _ _ _ _ Meter A E Count).
Qed.
Definition carry_beforeTurns cap n q C B dst :=
 let k:=level n in metPast cap (S n) (upperP k) (secondSize n q C) 3 (olderTwo k C B) dst.
Theorem carry_expose_turns cap n q C B c :
 let k:=level n in
 7<=k -> C=rootDate k -> lowerBand k q -> wideRoom k q ->
 carry_atSecond cap n q C B c ->
 exists dst,c -[tm]->* dst /\ carry_beforeTurns cap n q C B dst.
Proof.
 intros k K D H J A.
 pose proof (root_date k K) as F. rewrite <-D in F.
 destruct (budget_two n q C K H J F D) as (L & V & U).
 destruct (emitted_tags _ _ (finalCall C) (plain_second k K)) as [Len Tags].
 fold (secondMarker k C) in Len.
 set (gs:=passGaps (secondD k) (initialUpper k) (S (finalCall C)) (secondMarker k C)).
 fold gs in Len,Tags.
 assert (M:twoSize n q+length gs<=lin3e714_train.limit (Pnx (upperP k))).
 { rewrite Len. unfold secondSize in U. fold k in U. lia. }
 destruct (carry_pass_second_prefix cap (S n) (upperP k) _ gs (olderTwo k C B) c L V M Tags A)
   as (dst & Path & End).
 rewrite Len in End. exists dst. exact (conj Path End).
Qed.
Theorem carry_scan_unit cap n r f P q c gs p g hs B y :
 (1<=r)%Z -> 128<=P -> 1<=p -> 64<=y -> y+3+length hs<=lin3e714_train.limit P ->
 0<length hs -> Forall (taggedGap P) hs ->
 endBounds P y g ->
 (forall s,funding r f P q 3 s ->
   exists a,vtrain s (gs++dtsN p)=Some a /\ funding r f P y 2 a) ->
 tracked cap n r f P q (trailRuns gs (runsA p (Some g) (trailRuns hs B))) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n r false P (y+2+length hs) B dst.
Proof.
 intros R0 L J Q U H G E Train (s & W & A & t & F & D & -> & Meter).
 destruct (Train s F) as (a & T & V).
 destruct (close_unit r f P y a s _ _ hs R0 L Q U H G T V E) as (u & d & O & R & M).
 destruct (StepOKC_trans _ _ _ _ _ _ _ (full_motion _ _ _ _ O) (vtrainC_ok _ _ _ R)
   _ _ D (Lpin n) t (den B 0inf)) as (W1 & G1 & t1 & F1 & Path & Count).
 rewrite <-lin3e331_unit.markers in Path. unfold counted. rewrite view_unit,trailRuns_den by exact J.
 eexists. split;[exact Path|].
 exists d,W1,G1,t1. refine (conj M (conj F1 (conj eq_refl _))).
 exact (meter_unit cap _ _ _ _ _ _ _ _ _ _ _ _ Meter D O R Count).
Qed.
Lemma carry_second_strip_paid cap n f k u m B q c :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in let P:=(Pnx (upperP k)) in
 7<=k -> horizonX k<=u -> 0<h -> h<m -> pricesFit (secondD k) (initialUpper k) u m ->
 64<=q -> q+P+4+(m-h)<=lin3e714_train.limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 tracked cap n 10 f P q (paidRear d r u h (remainderAt d r u m h B)) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n 10 false P (q+P+3+(m-h)) B dst.
Proof.
 intros d r h P K U H J G Q V Pay A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 2 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (hs:=skipn h (passGaps d r u m)).
 destruct (second_remaining k u m h G) as [Len T]. fold d r hs in Len,T.
 pose proof (second_paid_end k u (q+P+1) K U H ltac:(fold P;lia) Pay) as E.
 destruct (carry_scan_unit cap n 10 f P q c [sixGap P] P _ hs B (q+P+1) ltac:(lia) L ltac:(lia) ltac:(lia)
   ltac:(lia) ltac:(lia) T E (fun s=>whole_train 10 f P q s ltac:(lia) L Q ltac:(lia)) A) as (dst & Run & D).
 exists dst. replace (q+P+3+(m-h)) with (q+P+1+2+length hs) by lia. exact (conj Run D).
Qed.
Lemma carry_second_strip_lean cap n f k u B q c p gs :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in let P:=(Pnx (upperP k)) in
 let x:=valueAt d r u h in
 7<=k -> horizonX k<=u -> 0<length gs -> Forall (taggedGap P) gs ->
 64<=q -> q+P+5+length gs<=lin3e714_train.limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 tracked cap n 10 f P q (leanRear d r u h p (trailRuns gs B)) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n 10 false P (q+P+4+length gs) B dst.
Proof.
 intros d r h P x K U J T Q V E D A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 2 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (second_lean_middle k u (S (S q+j)) p K U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (second_lean_end k u (q+P+2) K U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold d r h P x in Z0. lia. }
 destruct (carry_scan_unit cap n 10 f P q c (sixGap P::leanGs p j t) p _ gs B (q+P+2)
    ltac:(lia) L ltac:(lia) ltac:(lia) ltac:(lia) J T Out
    (fun s H=>short_train 10 f P p q s t ltac:(lia) L F Q ltac:(lia) H Z1 G) A) as (dst & Run & R).
 exists dst. replace (q+P+4+length gs) with (q+P+2+2+length gs) by lia. exact (conj Run R).
Qed.
Theorem carry_second_strip_turn cap n f k u m B q c :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in let P:=(Pnx (upperP k)) in
 7<=k -> horizonX k<=u -> 0<h -> h+2<=m ->
 canKeep d r u m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=lin3e714_train.limit P ->
 tracked cap n 10 f P q (putRear d r u m B) c ->
 exists dst,c -[tm]->* dst /\ tracked cap n 10 false P (q+P+3+(m-h)) B dst.
Proof.
 intros d r h P K U H J (_ & _ & F & X & _) G Q V A.
 unfold putRear in A. fold h P in A.
 destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
 - apply Z.leb_le in Cost.
   exact (carry_second_strip_paid cap n f k u m B q c K U H ltac:(fold d r h;lia) G Q V Cost A).
 - apply Z.leb_gt in Cost.
   set (gs:=skipn (S h) (passGaps d r u m)).
   destruct (second_remaining k u m (S h) G) as [Len T]. fold d r gs in Len,T.
   pose proof (proj2 (aligned_drop d _ (second_lined k K) X (conj F Cost))) as D.
   destruct (carry_second_strip_lean cap n f k u B q c (fall d (valueAt d r u h)) gs K U ltac:(lia) T Q
     ltac:(fold h P;lia) (conj F Cost) D A) as (dst & Run & R).
   exists dst. replace (q+P+3+(m-h)) with (q+P+4+length gs) by lia. exact (conj Run R).
Qed.
Theorem carry_second_rewind cap n k u m B t :
 let d:=secondD k in let r:=initialUpper k in let P:=Pnx (upperP k) in
 7<=k -> horizonX k<=u -> second_guards k u m t ->
 forall (f:bool) w c,64<=w -> w+t*(P+3)+m+1<=lin3e714_train.limit P+savedCount d r u m t ->
 tracked cap n 10 f P w (rearAfter d r u m t B) c ->
 exists dst y,c -[tm]->* dst /\ tracked cap n 10 (match t with 0=>f | S _=>false end) P y B dst /\
 y+savedCount d r u m t=w+t*(P+3)+m.
Proof.
 intros d r P K U. induction t as [|t IH];intros Can f w c Q L A.
 - exists c,w. split;[apply evstep_refl|]. split;[exact A|]. cbn [Nat.mul savedCount]. lia.
 - destruct (Can t (Nat.lt_succ_diag_r _)) as (H & J & Step & G).
   fold d r in H,J,Step,G.
   set (z:=savedCount d r u m t) in *. set (h:=wideMarker d r (u+t)) in *.
   assert (Z:z<=m).
   { unfold z. clear -Can. induction t as [|t IH0];[exact (le_n _)|].
     pose proof (proj1 (proj2 (Can t ltac:(lia)))) as V. fold d r in V.
     specialize (IH0 (fun a X=>Can a ltac:(lia))). cbn [savedCount]. lia. }
   cbn [savedCount] in L. fold h in L.
   rewrite Nat.mul_succ_l in L |- *.
   destruct (carry_second_strip_turn cap n f k (u+t) z (rearAfter d r u m t B) w c K ltac:(lia)
     H J Step G Q ltac:(fold d r h P;lia) A) as (v & Run & D).
   fold d r h P in D.
   destruct (IH (fun a X=>Can a ltac:(lia)) false (w+P+3+(z-h)) v ltac:(lia) ltac:(fold z;lia) D)
      as (dst & y & Path & R & Y).
   exists dst,y. split;[exact (evstep_trans _ _ _ _ Run Path)|]. split;[destruct t;exact R|].
   cbn [savedCount]. fold h. fold z in Y. lia.
Qed.
Theorem carry_sweep_second cap n q C B c :
 let k:=level n in
 7<=k -> C=rootDate k -> lowerBand k q -> wideRoom k q ->
 twoGuards k C -> carry_beforeTurns cap n q C B c ->
 exists dst,c -[tm]->* dst /\
 tracked cap (S n) 10 false (Pnx (upperP k)) (afterTwo n q C) B dst.
Proof.
 intros k K D H J G A. pose proof (root_date k K) as F. rewrite <-D in F.
 destruct (budget_two n q C K H J F D) as (L & V & U).
 pose proof (proj1 (final_bounds k C K F)) as M.
 set (P:=Pnx (upperP k)) in *. set (x:=horizonX k) in *.
 assert (Q:64<=secondSize n q C) by (unfold secondSize;lia).
 destruct (carry_second_rewind cap (S n) k x (x/2) B (secondTurns k C) K (le_n _) G
    true (secondSize n q C) c Q ltac:(fold k P x in U |- *;lia) A) as (dst & y & Path & Out & E).
 assert (Z:savedCount (secondD k) (initialUpper k) x (x/2) (secondTurns k C)=secondMarker k C).
 { unfold secondTurns,secondMarker. cbn [savedCount]. fold x. replace (x+(finalCall C-x)) with (finalCall C) by lia. reflexivity. }
 rewrite Z in E. unfold secondSize in E. fold k P in E.
 exists dst. split;[exact Path|]. replace (afterTwo n q C) with y by (unfold afterTwo;fold k P x;lia). exact Out.
Qed.
