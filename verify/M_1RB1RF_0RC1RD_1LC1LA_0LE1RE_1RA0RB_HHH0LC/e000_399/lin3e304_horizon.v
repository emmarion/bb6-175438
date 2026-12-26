From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e257_forget lin3e261_birth lin3e263_age lin3e259_block lin3e221_loop lin3e255_depth lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e288_lifts lin3e288_class lin3e288_group lin3e287_level lin3e288_table lin3e297_offer.
Import ListNotations.
From L3 Require Import lin3e298_table lin3e20_zone lin3e227_upper lin3e299_loose lin3e228_loop lin3e298_range lin3e281_clear lin3e290_sizes lin3e300_group lin3e295_lift lin3e289_level lin3e298_depth lin3e296_ready lin3e294_result lin3e292_choose lin3e293_walk lin3e301_hit lin3e303_period lin3e304_criterion lin3e304_cap.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Horizon depth := forall m n irr l Rt v x u y a j w A b Q top c look i span,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A Q in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let tokenIn:=summit (S m) D mode Q r i in
 let answer:=lin3e294_result.finish (D (S m)) tokenIn z span in
 let t:=cycle_length m in let T:=16*b+t in let start:=empty_top z (snd answer) in
 let next:=delayed A b m 1 in let last:=D (S m) in
 let feed0:=currentR ka A T in let token:=terminal_input (S m) D next T feed0 in
 let offer:=new_offer last token start in let post:=new_top last token start in
 3<=depth -> i<turns depth -> ready_at m n irr l Rt v x u y a j w A b Q top c look i span ->
 2*pairsAt A T=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 exists R mid h, afterWord (fst answer) (sizeAt (fst answer) q span)=den R 0inf /\
 c -[tm]->+ mid /\ DatedInv n N l R (shelf d f p m) A next T start mid /\
 loaded last start /\
 (forall periods,0<periods ->
   (periods_fit ka A b m feed0 periods <-> periods<=h) /\
   (sized (S m) D next T feed0 (periods*t) <-> periods<=h)) /\
 (forall k, 0<h -> regular last -> lin3e288_lifts.gates last ->
 2<=k -> window ka (indexAt A T) (waitingAt A T) (t-1+k) ->
 2*pairsAt A (T+t)<=N ->
 2*pairsAt A (T+t)=2*pairsAt A Q+8*(i+1)+2^cycle_depth m /\
 loaded last post /\ (4100<=offer-tollL (Pnx (dP last)))%Z /\
 (forall e,dP e=Pnx (dP last) -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, mid -[tm]->+ dst /\ c -[tm]->+ dst /\
 DatedInv n N l (runsZ (Pnx (dP last)) [loose (Pnx (dP last)) offer] R)
    (shelf d f p m) A next (T+t) post dst).
Theorem depth_horizon depth : DepthInv depth -> Horizon depth.
Proof.
 intros Inv m n irr l Rt v x u y a j w A b Q top c look i span.
 intros ka N d f p D mode r q z tokenIn answer t T start next last feed0 tok offer post
    K I0 Entry.
 destruct (proj2 Inv m n irr l Rt v x u y a j w A b Q top c look i span K I0 Entry)
   as (N1 & Length & R & mid & Right & _ & _ & Run & Stop & E).
 destruct Entry as (_ & Date & _ & U & B & _ & _ & _ & Cost & _ & _ & Pay & Test & Sep & _).
 rewrite Date in Stop,N1,Cost.
 destruct (upper_regular ka v x u y a j w m ltac:(unfold ka,level;lia)) as [A0 [_ M]].
 pose proof (finish_gap last tokenIn z span A0 M Pay Test Sep) as Gap.
 assert (Start:loaded last start) by exact (loaded_gap last span (markers z) _ Sep Gap).
 destruct (capacity_cutoff n irr l R v x u y a j w A b m start mid Cost Stop)
   as (h & Limit & All).
 split;[exact N1|]. split;[exact Length|].
 exists R,mid,h. split;[exact Right|]. split;[exact Run|]. split;[exact Stop|].
 split;[exact Start|]. split;[exact All|].
 intros k Pos Reg Gates L W J. pose proof (proj2 Limit Pos) as High.
 assert (G:uniform (S (S m)) D).
 { intros j0 H. destruct (Nat.eq_dec j0 (S m)) as [->|Ne].
   - exact (conj Reg Gates).
   - exact (U j0 ltac:(lia)). }
 destruct (scalar_period n irr l R v x u y a j w A b m start span mid k
    B G L W J Stop E High Start)
    as (Rich & Count & Price & Fail & dst & Path & End).
 split;[rewrite <-N1;exact Count|].
 split;[exact Rich|]. split;[exact Price|]. split;[exact Fail|].
 exists dst. split;[exact Path|].
 exact (conj (progress_trans _ _ _ _ Run Path) End).
Qed.
Definition CapacityDepth d := DepthInv d /\ Horizon d.
Theorem capacity_successor d :
 3<=d -> CapacityDepth d -> CapacityDepth (S d).
Proof.
 intros L [H _]. pose proof (depth_successor d L H) as N.
 exact (conj N (depth_horizon _ N)).
Qed.
Theorem all_capacities d : 3<=d -> CapacityDepth d.
Proof.
 intro L. induction L.
 - pose proof (each_depth 3 (le_n _)) as Base. exact (conj Base (depth_horizon _ Base)).
 - apply capacity_successor;assumption.
Qed.
