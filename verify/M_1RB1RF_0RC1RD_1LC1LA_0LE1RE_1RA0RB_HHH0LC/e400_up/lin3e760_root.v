From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e17_val lin3e20_zone lin3e38_lvl lin3e41_tow lin3e108_l1 lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e675_drop lin3e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e717_lean lin3e718_six lin3e718_middle lin3e594_prefix lin3e716_iter lin3e695_drop lin3e695_base lin3e718_paid lin3e259_index lin3e702_case lin3e715_mark lin3e221_loop lin3e715_walk lin3e719_back lin3e719_rewind lin3e719_all lin3e719_room.
Import ListNotations.
From L3 Require Import lin3e760_second lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 valueAt wideMarker.
Definition metJoined cap n q T dst :=
 metRead cap (S n) (upperP (level n)) (joinedSize n q) T dst.
Theorem carry_sweep_unit cap n P q c gs p g hs B y :
 128<=P -> 1<=p -> 64<=y -> y+3+length hs<=lin3e714_train.limit P ->
 0<length hs -> Forall (taggedGap P) hs ->
 endBounds P y g ->
 (forall s,credit P q 3 s ->
   exists a,vtrain s (gs++dtsN p)=Some a /\ credit P y 2 a) ->
 metRead cap n P q (trailRuns gs (runsA p (Some g) (trailRuns hs B))) c ->
 exists dst,c -[tm]->* dst /\ metRead cap n P (y+2+length hs) B dst.
Proof.
 exact (carry_scan_unit cap n 9 false P q c gs p g hs B y ltac:(lia)).
Qed.
Lemma carry_strip_paid cap n k u m B q c :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 7<=k -> rootDate k<=u -> 0<h -> h<m -> validMarks k u m ->
 64<=q -> q+P+4+(m-h)<=lin3e714_train.limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 metRead cap n P q (paidRear d r u h (remainderAt d r u m h B)) c ->
 exists dst,c -[tm]->* dst /\ metRead cap n P (q+P+3+(m-h)) B dst.
Proof.
 intros d r h P K U H J G Q V Pay A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (hs:=skipn h (passGaps d r u m)).
 destruct (remaining_marks k u m h G) as [Len T]. fold d r hs in Len,T.
 pose proof (paid_end k u (q+P+1) K U H ltac:(fold P;lia) Pay) as E.
 destruct (carry_sweep_unit cap n P q c [sixGap P] P _ hs B (q+P+1) L ltac:(lia) ltac:(lia)
   ltac:(lia) ltac:(lia) T E (fun s=>paid_train P q s L Q ltac:(lia)) A) as (dst & Run & D).
 exists dst. replace (q+P+3+(m-h)) with (q+P+1+2+length hs) by lia. exact (conj Run D).
Qed.
Lemma carry_strip_lean cap n k u B q c p gs :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 let x:=valueAt d r u h in
 7<=k -> rootDate k<=u -> 0<length gs -> Forall (taggedGap P) gs ->
 64<=q -> q+P+5+length gs<=lin3e714_train.limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 metRead cap n P q (leanRear d r u h p (trailRuns gs B)) c ->
 exists dst,c -[tm]->* dst /\ metRead cap n P (q+P+4+length gs) B dst.
Proof.
 intros d r h P x K U J T Q V E D A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (lean_middle k u (S (S q+j)) p K U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (lean_end_bounds k u (q+P+2) K U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold d r h P x in Z0. lia. }
 destruct (carry_sweep_unit cap n P q c (sixGap P::leanGs p j t) p _ gs B (q+P+2)
    L ltac:(lia) ltac:(lia) ltac:(lia) J T Out
    (fun s H=>lean_train P p q s t L F Q ltac:(lia) H Z1 G) A) as (dst & Run & R).
 exists dst. replace (q+P+4+length gs) with (q+P+2+2+length gs) by lia. exact (conj Run R).
Qed.
Theorem carry_strip_turn cap n k u m B q c :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 7<=k -> rootDate k<=u -> 0<h -> h+2<=m ->
 canKeep d r u m -> validMarks k u m ->
 64<=q -> q+P+4+(m-h)<=lin3e714_train.limit P ->
 metRead cap n P q (putRear d r u m B) c ->
 exists dst,c -[tm]->* dst /\ metRead cap n P (q+P+3+(m-h)) B dst.
Proof.
 intros d r h P K U H J (_ & _ & F & X & _) G Q V A.
 unfold putRear in A. fold h P in A.
 destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
 - apply Z.leb_le in Cost.
   exact (carry_strip_paid cap n k u m B q c K U H ltac:(fold d r h;lia) G Q V Cost A).
 - apply Z.leb_gt in Cost.
   set (gs:=skipn (S h) (passGaps d r u m)).
   destruct (remaining_marks k u m (S h) G) as [Len T]. fold d r gs in Len,T.
   pose proof (proj2 (aligned_drop d _ (root_lined k K) X (conj F Cost))) as D.
   destruct (carry_strip_lean cap n k u B q c (fall d (valueAt d r u h)) gs K U ltac:(lia) T Q
     ltac:(fold h P;lia) (conj F Cost) D A) as (dst & Run & R).
   exists dst. replace (q+P+3+(m-h)) with (q+P+4+length gs) by lia. exact (conj Run R).
Qed.
Theorem carry_rewind cap n k u m B t :
 let d:=lowD k 3 in let r:=due k 0 in let P:=upperP k in
 7<=k -> rootDate k<=u -> sweepable k u m t ->
 forall w c,64<=w -> w+t*(P+3)+m+1<=lin3e714_train.limit P+savedCount d r u m t ->
 metRead cap n P w (rearAfter d r u m t B) c ->
 exists dst y,c -[tm]->* dst /\ metRead cap n P y B dst /\
 y+savedCount d r u m t=w+t*(P+3)+m.
Proof.
 intros d r P K U. induction t as [|t IH];intros Can w c Q L A.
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
   destruct (carry_strip_turn cap n k (u+t) z (rearAfter d r u m t B) w c K ltac:(lia)
     H J Step G Q ltac:(fold d r h P;lia) A) as (v & Run & D).
   fold d r h P in D.
   destruct (IH (fun a X=>Can a ltac:(lia)) (w+P+3+(z-h)) v ltac:(lia) ltac:(fold z;lia) D)
      as (dst & y & Path & R & Y).
   exists dst,y. split;[exact (evstep_trans _ _ _ _ Run Path)|]. split;[exact R|].
   cbn [savedCount]. fold h. fold z in Y. lia.
Qed.
Theorem carry_return_rear cap n q c B :
 let k:=level n in let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> lowerBand k q -> wideRoom k q ->
 metJoined cap n q (rearAfter d r C (markerAt 2 C) (countTurns k q) B) c ->
 exists dst,c -[tm]->* dst /\ metRead cap (S n) (upperP k) (afterRootSize n q) B dst.
Proof.
 intros k C d r K H J A.
 destruct (root_space n q K H J) as [L U].
 pose proof (whole_row k q K H J) as S0.
 destruct (carry_rewind cap (S n) k C (markerAt 2 C) B (countTurns k q) K (le_n _) S0
    (joinedSize n q) c L (Nat.le_trans _ _ _ U (Nat.le_add_r _ _)) A)
    as (dst & y & Run & R & E).
 unfold countTurns in E. cbn [savedCount] in E. fold C in E.
 pose proof (proj1 J) as F. fold C in F.
 replace (C+(q-C)) with q in E by lia. rewrite (proj1 (preceding_count k q K H)) in E.
 exists dst. split;[exact Run|]. unfold afterRootSize,countTurns. fold k C. replace
   (joinedSize n q+S (q-C)*(upperP k+3)+markerAt 2 C-18) with y by lia. exact R.
Qed.
