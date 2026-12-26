From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e261_birth lin3e263_age lin3e259_block lin3e221_loop lin3e255_depth lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e288_lifts lin3e288_class lin3e288_group lin3e287_level lin3e297_offer.
Import ListNotations.
From L3 Require Import lin3e298_table lin3e20_zone lin3e227_upper lin3e299_loose lin3e281_clear lin3e290_sizes lin3e300_group lin3e295_lift lin3e289_level lin3e296_ready lin3e294_result lin3e292_choose lin3e293_walk lin3e304_criterion lin3e304_horizon lin3e305_after.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem paid_horizon depth J m n irr l Rt v x u y a j w A b Q top c look i span :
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
 0<J -> long_enough A b m J look -> regular last -> lin3e288_lifts.gates last ->
 2*pairsAt A (T+J*t)<=N /\
 2*pairsAt A T=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 exists R mid h, afterWord (fst answer) (sizeAt (fst answer) q span)=den R 0inf /\
 c -[tm]->+ mid /\ DatedInv n N l R (shelf d f p m) A next T start mid /\
 loaded last start /\ J<=h /\
 (forall periods,0<periods ->
   (periods_fit ka A b m feed0 periods <-> periods<=h) /\
   (sized (S m) D next T feed0 (periods*t) <-> periods<=h)) /\
 2*pairsAt A (T+t)=2*pairsAt A Q+8*(i+1)+2^cycle_depth m /\
 loaded last post /\ (4100<=offer-tollL (Pnx (dP last)))%Z /\
 (forall e,dP e=Pnx (dP last) -> (0<=dM e)%Z -> ~InvLd e (seedRow e offer)) /\
 exists dst, mid -[tm]->+ dst /\ c -[tm]->+ dst /\
 DatedInv n N l (runsZ (Pnx (dP last)) [loose (Pnx (dP last)) offer] R)
    (shelf d f p m) A next (T+t) post dst.
Proof.
 intros ka N d f p D mode r q z tokenIn answer t T start next last feed0 tok offer post
    K I0 Entry Pos L Reg Gates.
 destruct (proj2 (all_capacities depth K) m n irr l Rt v x u y a j w A b Q top c look i span K I0 Entry)
    as (Size & Fit & R & mid & h & Right & Path & H & Load & Cut & Run).
 destruct Entry as (_ & Date & _ & _ & B & _ & _ & W & _).
 destruct (after_window n irr A b m Q look i J ltac:(unfold level;lia) B Date W Pos L)
    as (Fits & All & Budget & Look & Window).
 pose proof (proj1 (proj1 (Cut J Pos)) Fits) as HJ.
 split;[exact All|]. split;[exact Size|]. split;[exact Fit|].
 exists R,mid,h. split;[exact Right|]. split;[exact Path|]. split;[exact H|].
 split;[exact Load|]. split;[exact HJ|]. split;[exact Cut|].
 exact (Run (look-t) (Nat.lt_le_trans 0 J h Pos HJ) Reg Gates Look Window Budget).
Qed.
